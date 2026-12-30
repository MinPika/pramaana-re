"""Compare each Prameya theorem's cited Rules with the axioms its reconstructed Lean proof uses.

For every Theorem/Scenario block of an upstream .pr file, collect the Rule labels cited in its proof (following
cited theorem labels), ask Lean for `#print axioms` of the matching reconstructed theorem, and report the
difference. Also checks that every block label of the .pr file is mentioned in the Lean file.
"""
import re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILES = {
    "1-csa-deviation-count.pr": ("Ex1_CSA", "Ex1", [
        "scenario1", "scenario2", "consistent_consent_rating_fails_C034", "table_style_memo_fails_C001_C034",
        "one_row_cannot_rate_both"]),
    "2-indenture-dormant-subsidiaries.pr": ("Ex2_Indenture", "Ex2", [
        "faithful_markup_fails_C030", "capped_draft_does_not_deviate"]),
    "3-sec-settlement-subtotal.pr": ("Ex3_Settlement", "Ex3", [
        "scenario1", "scenario2", "scenario3", "nine_rows_fail_C004_C005_C006"]),
    "4-fund-catch-up.pr": ("Ex4_CatchUp", "Ex4", [
        "scenario1", "scenario2", "T_2fc_16t4", "memo_on_playbook_catchup_fails_C012",
        "principle_and_rule_disjoint", "T_2fc_16t1", "T_2fc_16t2", "T_2fc_16t3"]),
}
HEAD = re.compile(r"^(Rule|Definition|Table|Concept|Theorem|Scenario) \((.*?)\)")
LABEL = re.compile(r"^(?:Section|Article|Rule) (\S+) — ")
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}


def lean_name(label):
    return "R_" + re.sub(r"[^0-9A-Za-z]", "_", label)


def parse(path):
    """-> (kind by label, [(title, cited labels)] for each Theorem/Scenario in order)."""
    kinds, checks, cur = {}, [], None
    for line in path.read_text().splitlines():
        m = HEAD.match(line)
        if m:
            kind, inner = m.groups()
            lab = LABEL.match(inner)
            label = lab.group(1) if lab else None
            if label:
                kinds[label] = kind
            cur = None
            if kind in ("Theorem", "Scenario"):
                cur = (label or inner, set())
                checks.append(cur)
        if cur:
            for cite in re.findall(r"\[([^\]]*)\]\.?\s*$", line):
                cite = re.sub(r"^checked: follows from ", "", cite).split(";")
                for part in cite:
                    if part.strip().startswith("from "):
                        continue
                    for tok in re.split(r"[,\s]+", part):
                        if tok and tok not in ("Articles", "Sections", "Section", "Article", "Rule", "Rules"):
                            cur[1].add(tok)
    return kinds, checks


def axioms_used(module, ns, names):
    src = f"import PrameyaRE.{module}\n" + "".join(f"#print axioms {ns}.{n}\n" for n in names)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(src)
    out = subprocess.run(["lake", "env", "lean", f.name], cwd=ROOT / "lean", capture_output=True, text=True).stdout
    used = {}
    for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", out, re.S):
        used[m.group(1)] = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    return used


bad = 0
for pr, (module, ns, names) in FILES.items():
    kinds, checks = parse(ROOT / "upstream/examples" / pr)
    lean_src = (ROOT / "lean/PrameyaRE" / f"{module}.lean").read_text()
    missing = [l for l in kinds if l not in lean_src and lean_name(l) not in lean_src]
    theorem_cites = {t: c for t, c in checks if t in kinds}
    used = axioms_used(module, ns, names)
    print(f"\n== {pr}: {len(kinds)} labelled blocks, {len(checks)} checks; labels absent from Lean: {missing or 'none'}")
    bad += len(missing)
    assert len(checks) == len(names), (pr, len(checks), len(names))
    for (title, cites), name in zip(checks, names):
        closed = set(cites)
        for c in cites:
            closed |= theorem_cites.get(c, set())
        cited_rules = {lean_name(c) for c in closed if kinds.get(c) == "Rule"}
        got = used[f"{ns}.{name}"]
        rules = {a.split(".")[-1] for a in got if a.split(".")[-1].startswith("R_")}
        other = {a for a in got if not a.split(".")[-1].startswith("R_")} - TRUSTED
        extra, unused = sorted(rules - cited_rules), sorted(cited_rules - rules)
        ok = not extra and not unused
        bad += not ok
        print(f"  {'OK  ' if ok else 'DIFF'} {name}: {len(rules)} rule axioms used, {len(cited_rules)} cited"
              + (f"; used but not cited: {extra}" if extra else "")
              + (f"; cited but not used: {unused}" if unused else "")
              + (f"; other axioms: {sorted(other)}" if other else ""))
sys.exit(1 if bad else 0)
