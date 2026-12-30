"""Two-version check: a second, independent formalizer restates each rule from its quoted passage, and Lean
decides whether the two statements are equivalent.

    nversion.py prep  Ex1 [example names...]   -> nversion/Ex1_vocab.lean.txt, nversion/Ex1_tasks.jsonl
    nversion.py check Ex1                      -> builds lean/PrameyaRE/V2/Ex1_Agree.lean, prints agreement

`prep` hides every document-derived axiom (statement and docstring) and the body of every number-bearing def,
leaving only vocabulary. Names listed after the example are left visible as worked examples and are not scored.
The second version goes in lean/PrameyaRE/V2/<Ex>.lean, namespace V2.<Ex>, same axiom names.
"""
import json, re, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ground, leandecl

ROOT = Path(__file__).resolve().parent
LEANDIR = ROOT.parent / "lean"
OUT = ROOT / "nversion"


def targets(ex, shown=()):
    lean, atoms, claims, _, _ = ground.load(ex)
    for kind, name, text, line in leandecl.fact_bearing(lean):
        c = claims.get(name)
        if kind == "axiom" and c and c["kind"] != "glue" and c["cites"] and name not in shown:
            yield name, c, atoms


def prep(ex, shown):
    lean, atoms, claims, _, _ = ground.load(ex)
    orig = lean.read_text().split("\n")
    hidden = {n for n, _, _ in targets(ex, shown)}
    facts = {name for _, name, _, _ in leandecl.fact_bearing(lean)}
    drop, patch = set(), {}
    for kind, name, text, line in leandecl.decls(lean):
        a, span = line - 1, text.count("\n") + 1
        if kind in ("theorem", "macro", "syntax") or name in hidden:
            drop |= set(range(a, a + span))
            k = a - 1
            if k >= 0 and orig[k].rstrip().endswith("-/"):          # the docstring belongs to the hidden item
                while "/--" not in orig[k]:
                    drop.add(k); k -= 1
                drop.add(k)
        elif kind == "def" and name in facts and name not in shown:
            patch[a] = orig[a].split(":=")[0].rstrip() + " := …   -- body hidden"
            drop |= set(range(a + 1, a + span))
    lines = [patch.get(i, l) for i, l in enumerate(orig) if i not in drop]
    OUT.mkdir(exist_ok=True)
    (OUT / f"{ex}_vocab.lean.txt").write_text(re.sub(r"\n{3,}", "\n\n", "\n".join(lines)))
    rows = [{"name": n, "kind": c["kind"],
             "passages": [{"addr": q["addr"], "quote": q["quote"], "atom": atoms[q["addr"]]["text"]} for q in c["cites"]]}
            for n, c, atoms in targets(ex, shown)]
    (OUT / f"{ex}_tasks.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
    print(ex, "hidden rules:", len(rows), "shown as examples:", list(shown))


def check(ex):
    lean = LEANDIR / "PrameyaRE" / f"{ground.LEAN[ex]}.lean"
    v2 = (LEANDIR / "PrameyaRE/V2" / f"{ex}.lean").read_text()
    names = [n for n in json.loads("[" + ",".join((OUT / f"{ex}_tasks.jsonl").read_text().split("\n")[:-1]) + "]")]
    names = [r["name"] for r in names]
    written = set(re.findall(r"^axiom\s+(\w+)", v2, re.M))
    defs = [f"{ex}.{n}" for k, n, _, _ in leandecl.decls(lean) if k == "def" and "." not in n]
    unfold = ", ".join(defs)
    body = [f"import PrameyaRE.V2.{ex}", "", f"namespace Agree.{ex}", ""]
    where = {}
    for n in names:
        if n not in written:
            continue
        for tag, goal, hyp in (("fwd", f"V2.{ex}.{n}", f"{ex}.{n}"), ("bwd", f"{ex}.{n}", f"V2.{ex}.{n}")):
            where[len(body) + 1] = (n, tag)
            body += [f"theorem {tag}_{n} : type_of% @{goal} := by",
                     f"  first",
                     f"  | exact @{hyp}",
                     f"  | (intros; have h := @{hyp}; grind)",
                     f"  | (intros; have h := @{hyp}; simp only [{unfold}] at *; grind)",
                     f"  | (intros; have h := @{hyp}; simp_all [{unfold}])",
                     f"  | (intros; have h := @{hyp}; simp [{unfold}] at *; grind)",
                     f"  | (intros; have h := @{hyp}; rename_i x; cases x <;> simp_all [{unfold}])",
                     f"  | (intros; have h := @{hyp}; rename_i x _; cases x <;> simp_all [{unfold}])",
                     f"  | (intros; have h := @{hyp}; (repeat' constructor) <;> simp_all [{unfold}])",
                     f"  | (intros; have h := @{hyp}; (repeat' constructor) <;> grind)",
                     f"  | (intros; have h := @{hyp}; rename_i x _; cases x <;> grind)",
                     f"  | (intros; have h := @{hyp}; rename_i x; cases x <;> grind)", ""]
    body.append(f"end Agree.{ex}")
    agree = LEANDIR / "PrameyaRE/V2" / f"{ex}_Agree.lean"
    agree.write_text("\n".join(body) + "\n")
    r = subprocess.run(["lake", "build", f"PrameyaRE.V2.{ex}_Agree"], cwd=LEANDIR, capture_output=True, text=True)
    failed = set()
    starts = sorted(where)
    for m in re.finditer(rf"error: PrameyaRE/V2/{ex}_Agree\.lean:(\d+):", r.stdout + r.stderr):
        line = int(m.group(1))
        failed.add(where[max(s for s in starts if s <= line)])
    res = {}
    for n in names:
        if n not in written:
            res[n] = "missing"
        else:
            f, b = (n, "fwd") not in failed, (n, "bwd") not in failed
            res[n] = "equivalent" if f and b else "v2 weaker" if f else "v2 stronger" if b else "different"
    for n, s in res.items():
        if s != "equivalent":
            print(f"  {ex}.{n}: {s}")
    tally = {s: list(res.values()).count(s) for s in sorted(set(res.values()))}
    print(ex, len(res), "rules", tally)
    (OUT / f"{ex}_agreement.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    cmd, ex, *rest = sys.argv[1:]
    prep(ex, rest) if cmd == "prep" else check(ex)
