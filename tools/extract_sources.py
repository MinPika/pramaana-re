"""Dump the documents, instructions and rubric of selected Harvey LAB tasks to plain text."""
import email, json, os, sys
from email import policy
from pathlib import Path

import openpyxl
from docx import Document
from docx.table import Table
from docx.text.paragraph import Paragraph

ROOT = Path(__file__).resolve().parents[1]
LAB = Path(os.environ.get("HARVEY_LAB", "harvey-labs/tasks"))      # a checkout of Harvey LAB
OUT = ROOT / "sources"
TASKS = {
    "1-csa": "contracts/banking/credit-support-annex-counterparty-paper-review",
    "2-indenture": "capital-markets/draft-markup-of-indenture",
    "3-sec-settlement": "corporate-governance/draft-markup-of-proposed-settlement-agreement",
    "4-fund-catch-up": "contracts/financing/subscription-agreement-counterparty-paper-review/scenario-01",
}


def docx_text(path):
    doc, out = Document(path), []
    for child in doc.element.body.iterchildren():
        tag = child.tag.rsplit("}", 1)[-1]
        if tag == "p":
            p = Paragraph(child, doc)
            if p.text.strip():
                style = p.style.name if p.style is not None else ""
                out.append(("# " if style.startswith("Heading") else "") + p.text.strip())
        elif tag == "tbl":
            for row in Table(child, doc).rows:
                cells = []
                for c in row.cells:
                    t = c.text.strip().replace("\n", " / ")
                    if not cells or cells[-1] != t:
                        cells.append(t)
                out.append("| " + " | ".join(cells) + " |")
            out.append("")
    return "\n".join(out)


def xlsx_text(path):
    vals = openpyxl.load_workbook(path, data_only=True)
    forms = openpyxl.load_workbook(path, data_only=False)
    out = []
    for ws in forms.worksheets:
        out.append(f"## sheet: {ws.title}  ({ws.dimensions})")
        wv = vals[ws.title]
        for row in ws.iter_rows():
            for c in row:
                if c.value is None:
                    continue
                v = wv[c.coordinate].value
                f = f"   [formula {c.value}]" if isinstance(c.value, str) and c.value.startswith("=") else ""
                out.append(f"{c.coordinate}: {v!r}{f}")
    return "\n".join(out)


def eml_text(path):
    m = email.message_from_bytes(path.read_bytes(), policy=policy.default)
    head = "\n".join(f"{k}: {m[k]}" for k in ("From", "To", "Cc", "Date", "Subject") if m[k])
    body = m.get_body(preferencelist=("plain", "html"))
    return head + "\n\n" + (body.get_content() if body else "")


def pptx_text(path):
    from pptx import Presentation
    out = []
    for i, slide in enumerate(Presentation(path).slides, 1):
        out.append(f"## slide {i}")
        for shape in slide.shapes:
            if shape.has_text_frame and shape.text_frame.text.strip():
                out.append(shape.text_frame.text.strip())
            if getattr(shape, "has_table", False) and shape.has_table:
                for row in shape.table.rows:
                    out.append("| " + " | ".join(c.text.strip() for c in row.cells) + " |")
    return "\n".join(out)


READERS = {".docx": docx_text, ".xlsx": xlsx_text, ".eml": eml_text, ".pptx": pptx_text}


def dump(src, dst):
    """Write one task's documents and task.json under dst as text; return the task dict."""
    dst.mkdir(parents=True, exist_ok=True)
    for f in sorted((src / "documents").iterdir()):
        fn = READERS.get(f.suffix)
        if fn:
            (dst / (f.name + ".txt")).write_text(fn(f))
        else:
            print("  no reader for", f.name, file=sys.stderr)
    task = json.loads((src / "task.json").read_text())
    (dst / "task.json").write_text(json.dumps(task, indent=1, ensure_ascii=False))
    return task


if __name__ == "__main__":
    for key, rel in TASKS.items():
        task = dump(LAB / rel, OUT / key)
        print(key, {k: (len(v) if hasattr(v, "__len__") else v) for k, v in task.items()})
