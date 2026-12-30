"""Split a Lean file into top-level declarations and pull out the literals each one states."""
import re
from fractions import Fraction
from pathlib import Path

HEAD = re.compile(r"^(?:noncomputable\s+|private\s+)?(axiom|def|theorem|opaque|inductive|abbrev|instance|macro|example|lemma|"
                  r"namespace|end|open|section|syntax)\b\s*([\w.]*)")
NUM = re.compile(r"(?<![\w.])\d+(?:\.\d+)?(?![\w])")


def strip_comments(src):
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), src, flags=re.S)
    return re.sub(r"--.*", "", src)


def decls(path):
    """Yield (kind, name, text, first_line) for each top-level declaration, comments removed."""
    lines = strip_comments(Path(path).read_text()).split("\n")
    starts = [i for i, l in enumerate(lines) if HEAD.match(l)]
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        kind, name = HEAD.match(lines[a]).groups()
        yield kind, name, "\n".join(lines[a:b]).rstrip(), a + 1


def constructors(path):
    """Map constructor name -> enum name, for every `inductive` in the file."""
    out = {}
    for kind, name, text, _ in decls(path):
        if kind == "inductive":
            for c in re.findall(r"\|\s*(\w+)", text.split("deriving")[0]):
                out[c] = name
    return out


def stated(text):
    """The part of a declaration that states something: all of an axiom or def, a theorem up to its proof."""
    return text


def numbers(text):
    return [Fraction(x) for x in NUM.findall(text)]


def idents(text):
    return set(re.findall(r"(?<![\w])\.?([A-Za-z_]\w*)", text))


def fact_bearing(path):
    """Declarations that put document content into the trusted base: every axiom, and every def that states a
    number or a case table."""
    for kind, name, text, line in decls(path):
        body = text.split(":=", 1)[-1] if kind == "def" else text
        if kind == "axiom" or (kind == "def" and (numbers(body) or re.search(r"^\s*\|.*=>", body, re.M))):
            yield kind, name, text, line


if __name__ == "__main__":
    import sys
    for p in sys.argv[1:]:
        rows = list(fact_bearing(p))
        print(p, len(rows))
        for kind, name, text, line in rows:
            print(f"  {line:4} {kind:6} {name:38} nums={sorted(set(map(str, numbers(text))))[:8]}")
