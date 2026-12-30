"""Deterministic atom store: every paragraph, table cell, spreadsheet cell, email line and rubric criterion of a
task, each with an address. No model is involved; the same bytes always give the same atoms.

    atoms.py <task_dir> <out.jsonl>

Address forms (file name first):
    x.docx#p12            12th non-empty paragraph
    x.docx#t3.r2          row 2 of table 3 (cells joined by " | ");  x.docx#t3.r2.c4 is one cell
    x.xlsx#Sheet!M17      one cell (`value` is the cached value, `formula` the formula if any)
    x.eml#l7              7th non-empty body line;  x.eml#Subject etc. for headers
    task.json#instructions,  task.json#C-012
"""
import email, hashlib, json, sys
from email import policy
from pathlib import Path

import openpyxl
from docx import Document
from docx.table import Table
from docx.text.paragraph import Paragraph


def docx_atoms(path):
    doc, p, t = Document(path), 0, 0
    for child in doc.element.body.iterchildren():
        tag = child.tag.rsplit("}", 1)[-1]
        if tag == "p":
            text = Paragraph(child, doc).text.strip()
            if text:
                p += 1
                yield f"p{p}", {"text": text}
        elif tag == "tbl":
            t += 1
            for r, row in enumerate(Table(child, doc).rows, 1):
                cells = [c.text.strip() for c in row.cells]
                yield f"t{t}.r{r}", {"text": " | ".join(cells)}
                for c, text in enumerate(cells, 1):
                    if text:
                        yield f"t{t}.r{r}.c{c}", {"text": text}


def xlsx_atoms(path):
    vals = openpyxl.load_workbook(path, data_only=True)
    forms = openpyxl.load_workbook(path, data_only=False)
    for ws in forms.worksheets:
        for row in ws.iter_rows():
            for c in row:
                if c.value is None:
                    continue
                v = vals[ws.title][c.coordinate].value
                atom = {"text": "" if v is None else str(v)}
                if isinstance(v, (int, float)) and not isinstance(v, bool):
                    atom["value"] = v
                if isinstance(c.value, str) and c.value.startswith("="):
                    atom["formula"] = c.value
                yield f"{ws.title}!{c.coordinate}", atom


def eml_atoms(path):
    m = email.message_from_bytes(path.read_bytes(), policy=policy.default)
    for k in ("From", "To", "Cc", "Date", "Subject"):
        if m[k]:
            yield k, {"text": str(m[k])}
    body = m.get_body(preferencelist=("plain", "html"))
    lines = [x.strip() for x in (body.get_content() if body else "").splitlines()]
    for i, text in enumerate((x for x in lines if x), 1):
        yield f"l{i}", {"text": text}


def task_atoms(path):
    task = json.loads(path.read_text())
    yield "instructions", {"text": task["instructions"]}
    for c in task["criteria"]:
        yield c["id"], {"text": f'{c["title"]} :: {c["match_criteria"]}'}


READERS = {".docx": docx_atoms, ".xlsx": xlsx_atoms, ".eml": eml_atoms}


def atoms(task_dir):
    files = sorted((task_dir / "documents").iterdir()) + [task_dir / "task.json"]
    for f in files:
        reader = task_atoms if f.name == "task.json" else READERS.get(f.suffix)
        if not reader:
            continue
        sha = hashlib.sha256(f.read_bytes()).hexdigest()[:16]
        for loc, atom in reader(f):
            yield {"addr": f"{f.name}#{loc}", "sha": sha, **atom}


if __name__ == "__main__":
    task_dir, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.parent.mkdir(parents=True, exist_ok=True)
    rows = list(atoms(task_dir))
    out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
    print(out, len(rows), "atoms")
