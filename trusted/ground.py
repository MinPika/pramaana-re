"""Grounding checker: test an untrusted extractor's Lean facts against the deterministic atom store.

For every fact-bearing declaration (each axiom, each def that states a number or a case table) the extractor
must supply a claim: source addresses with verbatim quotes, or the label `glue`. The checker accepts a
declaration only if

  1. every cited address exists and the quote is a substring of that atom;
  2. every number the declaration states can be read off the quotes (money, percent, number words);
  3. every enum value the declaration states is named in the quotes.

It never reads the model's reasoning, only the bytes. Run:  ground.py [Ex1 Ex2 ...]
"""
import json, re, sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import leandecl

ROOT = Path(__file__).resolve().parent
LEAN = {"Ex1": "Ex1_CSA", "Ex2": "Ex2_Indenture", "Ex3": "Ex3_Settlement", "Ex4": "Ex4_CatchUp"}
STRUCTURAL = {Fraction(0), Fraction(100)}          # zero, and the denominator of "per cent"

WORDS = {w: i for i, w in enumerate(
    "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen "
    "seventeen eighteen nineteen twenty".split())}
WORDS.update(thirty=30, forty=40, fifty=50, sixty=60, seventy=70, eighty=80, ninety=90, hundred=100)
SCALE = {"thousand": 10**3, "million": 10**6, "billion": 10**9, "k": 10**3, "m": 10**6, "mm": 10**6, "bn": 10**9}
NUMBER = re.compile(r"(\$\s*)?(\d[\d,]*(?:\.\d+)?)(?:\s*(million|billion|thousand)\b|(?<=\d)(mm|bn|m|k)\b)?(\s*%)?",
                    re.I)
TENS = re.compile(r"\b(twenty|thirty|forty|fifty|sixty|seventy|eighty|ninety)[- ](one|two|three|four|five|six|"
                  r"seven|eight|nine)\b", re.I)


def norm(s):
    s = s.translate(str.maketrans({"“": '"', "”": '"', "‘": "'", "’": "'", "–": "-", "—": "-", "\u00a0": " "}))
    return re.sub(r"\s+", " ", s).strip()


def quote_numbers(text):
    """Every number a passage states, as exact rationals."""
    out = set()
    for dollar, digits, word, suffix, pct in NUMBER.findall(text):
        n = Fraction(digits.replace(",", ""))
        scale = word or (suffix if dollar else "")
        out.add(n * SCALE[scale.lower()] if scale else n)
        if pct:
            out.add(n / 100)
    low = text.lower()
    for tens, unit in TENS.findall(low):
        out.add(Fraction(WORDS[tens] + WORDS[unit]))
    low = TENS.sub(" ", low)
    out.update(Fraction(v) for w, v in WORDS.items() if re.search(rf"\b{w}\b", low))
    return out


def phrases(ex, ctor, lexicon):
    return lexicon.get(f"{ex}.{ctor}") or [re.sub(r"(?<=[a-z])(?=[A-Z0-9])|_", " ", ctor)]


def check_decl(ex, text, claim, atoms, ctors, lexicon):
    """Return (status, reasons) for one declaration text against its claim."""
    if claim is None:
        return "FAIL", ["no claim"]
    if claim["kind"] == "glue":
        return "GLUE", []
    if not claim["cites"]:
        return "FAIL", ["no citation"]
    reasons, passages, found = [], [], set()
    for c in claim["cites"]:
        atom = atoms.get(c["addr"])
        if atom is None:
            reasons.append(f"no such address {c['addr']}")
        elif norm(c["quote"]) not in norm(atom["text"]):
            reasons.append(f"quote not in {c['addr']}")
        else:
            passages.append(norm(c["quote"]))
            if "value" in atom and norm(c["quote"]) == norm(atom["text"]):
                found.add(Fraction(str(atom["value"])))
    joined = " ¦ ".join(passages)
    found |= quote_numbers(joined)
    for n in sorted(set(leandecl.numbers(text)) - STRUCTURAL - found):
        reasons.append(f"number {n} not in quotes")
    low = joined.lower()
    for ctor in sorted(leandecl.idents(text) & ctors.keys()):
        if not any(norm(p).lower() in low for p in phrases(ex, ctor, lexicon)):
            reasons.append(f"value {ctor} not in quotes")
    return ("FAIL", reasons) if reasons else ("GROUNDED", [])


def load(ex, lean_dir=None):
    lean = Path(lean_dir or ROOT.parent / "lean/PrameyaRE") / f"{LEAN[ex]}.lean"
    atoms = {a["addr"]: a for a in map(json.loads, (ROOT / f"atoms/{ex}.jsonl").open())}
    claims = {c["lean"]: c for c in map(json.loads, (ROOT / f"claims/{ex}.jsonl").open())}
    lexicon = json.loads((ROOT / "claims/lexicon.json").read_text())
    return lean, atoms, claims, leandecl.constructors(lean), lexicon


def check(ex, lean_dir=None):
    lean, atoms, claims, ctors, lexicon = load(ex, lean_dir)
    return {name: (kind, claims.get(name, {}).get("kind"), *check_decl(ex, text, claims.get(name), atoms, ctors, lexicon))
            for kind, name, text, _ in leandecl.fact_bearing(lean)}


if __name__ == "__main__":
    total = {}
    for ex in sys.argv[1:] or LEAN:
        res = check(ex)
        for name, (kind, ckind, status, reasons) in res.items():
            total[status] = total.get(status, 0) + 1
            if status == "FAIL":
                print(f"{ex}.{name:32} FAIL  {'; '.join(reasons)}")
        tally = {s: sum(r[2] == s for r in res.values()) for s in ("GROUNDED", "GLUE", "FAIL")}
        print(f"{ex}: {len(res)} declarations  {tally}")
    print("all:", total)
    sys.exit(1 if total.get("FAIL") else 0)
