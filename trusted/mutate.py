"""Corrupt one fact at a time and record which check notices.

For every grounded declaration, generate single-token corruptions of three kinds:
  NUM    a stated number changed (+1, x10, or swapped for another number from the same file)
  ENUM   a stated enum value replaced by its sibling
  LOGIC  a comparison, connective, equality or negation flipped
and ask (a) does the grounding checker reject it, and with --lean N, (b) does `lake build` still pass.

    mutate.py [--lean N] [--sample K]      -> results/mutants.jsonl and a summary table
"""
import argparse, json, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ground, leandecl

ROOT = Path(__file__).resolve().parent
LEANDIR = ROOT.parent / "lean"
LOGIC = [(r"≤", "<"), (r"(?<![\w])<(?![;|=\-])", "≤"), (r"≥", ">"), (r"(?<![=\-])>(?![=;])", "≥"), (r"≤", "≥"),
         (r"≥", "≤"), (r"(?<![:≠<>!]) = ", " ≠ "), (r"¬ ?", ""), (r"∧", "∨"), (r"∨", "∧")]


def fmt(n):
    return str(n.numerator) if n.denominator == 1 else f"({n.numerator} / {n.denominator})"


def swap_at(text, m, new):
    return text[:m.start()] + new + text[m.end():]


def mutants(text, ctors, pool):
    """Yield (kind, note, mutated_text). The declaration head (kind and name) is left alone."""
    head = re.match(r"\S+\s+\S+", text).end()
    for m in leandecl.NUM.finditer(text, head):
        n = Fraction(m.group())
        near = min((x for x in pool if x != n), key=lambda x: abs(x - n), default=None)
        for new, why in ((n + 1, "+1"), (n * 10, "x10"), (near, "sibling number")):
            if new is not None and new != n:
                yield "NUM", f"{m.group()} -> {fmt(new)} ({why})", swap_at(text, m, fmt(new))
    for m in re.finditer(r"(?<![\w])(\.?)([A-Za-z_]\w*)", text[head:]):
        ctor = m.group(2)
        if ctor in ctors:
            sibs = [c for c, e in ctors.items() if e == ctors[ctor]]
            new = sibs[(sibs.index(ctor) + 1) % len(sibs)]
            if new != ctor:
                a, b = head + m.start(2), head + m.end(2)
                yield "ENUM", f"{ctor} -> {new}", text[:a] + new + text[b:]
    for pat, new in LOGIC:
        for m in re.finditer(pat, text[head:]):
            a, b = head + m.start(), head + m.end()
            yield "LOGIC", f"{m.group().strip() or 'neg'} -> {new.strip() or 'removed'} @{a}", text[:a] + new + text[b:]


def collect():
    out = []
    for ex in ground.LEAN:
        lean, atoms, claims, ctors, lexicon = ground.load(ex)
        rows = list(leandecl.fact_bearing(lean))
        pool = {n for _, _, t, _ in rows for n in leandecl.numbers(t)} - ground.STRUCTURAL
        for kind, name, text, line in rows:
            claim = claims.get(name)
            if ground.check_decl(ex, text, claim, atoms, ctors, lexicon)[0] != "GROUNDED":
                continue
            for mkind, note, new in mutants(text, ctors, pool):
                status, reasons = ground.check_decl(ex, new, claim, atoms, ctors, lexicon)
                out.append({"ex": ex, "decl": name, "decl_kind": kind, "line": line, "span": text.count("\n") + 1,
                            "kind": mkind, "note": note, "text": new, "grounding_rejects": status == "FAIL",
                            "reasons": reasons})
    return out


def lean_builds(mut, work):
    """True if the project still builds with this one declaration replaced."""
    for name in ground.LEAN.values():                       # undo the previous mutant in this lane
        shutil.copy(LEANDIR / "PrameyaRE" / f"{name}.lean", work / "PrameyaRE" / f"{name}.lean")
    f = work / "PrameyaRE" / f"{ground.LEAN[mut['ex']]}.lean"
    orig = (LEANDIR / "PrameyaRE" / f.name).read_text().split("\n")
    a = mut["line"] - 1
    new = mut["text"].split("\n")
    f.write_text("\n".join(orig[:a] + new + [""] * (mut["span"] - len(new)) + orig[a + mut["span"]:]))
    r = subprocess.run(["lake", "build"], cwd=work, capture_output=True, text=True)
    mut["lean_errors"] = sorted(set(re.findall(r"error: PrameyaRE/([\w/]+)\.lean", r.stdout + r.stderr)))
    return r.returncode == 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", type=int, default=0, help="worker count for lake builds (0 = skip)")
    ap.add_argument("--sample", type=int, default=0, help="build only this many mutants (0 = all)")
    args = ap.parse_args()
    muts = collect()
    if args.lean:
        todo = muts if not args.sample else random.Random(0).sample(muts, min(args.sample, len(muts)))
        tmp = Path(tempfile.mkdtemp(prefix="mut_"))
        works = []
        for i in range(args.lean):
            shutil.copytree(LEANDIR, tmp / str(i), symlinks=True)
            works.append(tmp / str(i))

        def run(job):
            i, mut = job
            mut["lean_builds"] = lean_builds(mut, works[i % args.lean])

        # one worker directory per thread: chunk jobs by worker index
        def lane(k):
            for j, mut in enumerate(todo):
                if j % args.lean == k:
                    run((k, mut))

        with ThreadPoolExecutor(args.lean) as pool:
            list(pool.map(lane, range(args.lean)))
        shutil.rmtree(tmp)
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results/mutants.jsonl").write_text("".join(json.dumps(m, ensure_ascii=False) + "\n" for m in muts))
    print(f"{'kind':6} {'n':>5} {'grounding rejects':>18} {'built':>6} {'proofs break':>13} {'neither':>8}")
    for k in ("NUM", "ENUM", "LOGIC"):
        ms = [m for m in muts if m["kind"] == k]
        g = sum(m["grounding_rejects"] for m in ms)
        built = [m for m in ms if "lean_builds" in m]
        brk = sum(not m["lean_builds"] for m in built)
        neither = sum(m["lean_builds"] and not m["grounding_rejects"] for m in built)
        print(f"{k:6} {len(ms):5} {g:18} {len(built):6} {brk:13} {neither:8}")
    built = [m for m in muts if "lean_builds" in m]
    bridge_only = sum(m.get("lean_errors") == ["Ex3_Bridge"] for m in built)
    print(f"caught only by the generated-table bridge: {bridge_only}")
