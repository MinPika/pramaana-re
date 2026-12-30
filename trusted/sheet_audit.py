"""Model-free Pass 1 for spreadsheets: find printed totals that disagree with the cells they total.

No model reads the sheet. A sum rule is accepted only when the sheet itself confirms it in other cells, and a cell
is flagged only when it breaks a rule that its neighbours obey:

  across  a column headed "Total": each row should equal the sum of the numeric block to its left. If that holds
          in most rows, the rows where it fails are flagged.
  down    a row labelled "Total"/"Subtotal": each numeric column should equal the sum of some set of rows above
          (the block above, all data rows, the subtotals, or the rows sharing the label row's flag value). If one
          set explains most columns of that row, the columns it does not explain are flagged.

    sheet_audit.py <xlsx or directory> ...       -> one line per flag, then counts
"""
import re, sys
from fractions import Fraction
from pathlib import Path

import openpyxl

sys.path.insert(0, str(Path(__file__).parent))
from gen_sheet import number

TOTAL = re.compile(r"\b(sub|grand)?\s*-?totals?\b", re.I)
NOT_ADDITIVE = re.compile(r"%|percent|rate|avg|average|ratio|margin|multiple|price|per |yield|share|variance|change", re.I)


def grid(ws):
    text, num = {}, {}
    for row in ws.iter_rows():
        for c in row:
            if c.value is None:
                continue
            n = number(c.value)
            if n is not None:
                num[c.row, c.column] = n
            else:
                text[c.row, c.column] = str(c.value).strip()
    return text, num


def label(text, r):
    cols = sorted(c for (rr, c) in text if rr == r)
    return text[r, cols[0]] if cols else ""


def close(a, b):
    return abs(a - b) <= max(Fraction(1, 2), abs(b) / 10**6)


def across(text, num, rows, cols):
    """Flags for 'Total' columns."""
    out = []
    header = min((r for r, _ in text), default=None)
    for c in cols:
        if header is None or not TOTAL.search(text.get((header, c), "")):
            continue
        def left_sum(r):
            block, k = [], c - 1
            while (r, k) in num:
                block.append(num[r, k]); k -= 1
            return sum(block) if len(block) >= 2 else None
        tested = [(r, left_sum(r)) for r in rows if (r, c) in num and left_sum(r) is not None]
        bad = [(r, s) for r, s in tested if not close(num[r, c], s)]
        if len(tested) >= 4 and len(bad) <= len(tested) // 4:
            tier = "strict" if len(tested) >= 6 and len(bad) <= max(1, len(tested) // 10) else "loose"
            out += [((r, c), num[r, c], s, f"{tier}: row sum of {len(tested) - len(bad)}/{len(tested)} rows holds")
                    for r, s in bad]
    return out


def down(text, num, rows, cols):
    """Flags for 'Total' rows."""
    out = []
    totals = [r for r in rows if TOTAL.search(label(text, r))]
    for r in totals:
        above = [x for x in rows if x < r]
        data = [x for x in above if x not in totals]
        ncols = [c for c in cols if (r, c) in num]
        if len(ncols) < 3 or len(data) < 2:
            continue
        sets = {"all rows above": data, "subtotals above": [x for x in above if x in totals]}
        block = []
        for x in reversed(above):
            if x in totals or not any((x, c) in num for c in ncols):
                break
            block.append(x)
        sets["block above"] = block
        for (rr, fc), v in text.items():
            if rr == r and len(v) <= 12:
                same = [x for x in data if text.get((x, fc)) == v]
                if same:
                    sets[f"rows with {v!r} in column {openpyxl.utils.get_column_letter(fc)}"] = same
        best = None
        for name, members in sets.items():
            if len(members) < 2:
                continue
            sums = {c: sum(num.get((x, c), 0) for x in members) for c in ncols}
            ok = [c for c in ncols if close(num[r, c], sums[c])]
            if best is None or len(ok) > len(best[1]):
                best = (name, ok, sums)
        if best and len(best[1]) >= 2 and len(best[1]) >= len(ncols) - max(1, len(ncols) // 4):
            name, ok, sums = best
            header = min(x for x, _ in text)
            for c in ncols:
                if c in ok:
                    continue
                additive = not NOT_ADDITIVE.search(text.get((header, c), "")) and any(abs(num.get((x, c), 0)) > 1 for x in data)
                tier = "strict" if len(ok) >= 4 and len(ncols) - len(ok) == 1 and additive else "loose"
                out.append(((r, c), num[r, c], sums[c], f"{tier}: sum of {name} holds in {len(ok)}/{len(ncols)} columns"))
    return out


def audit(path):
    flags = []
    try:
        book = openpyxl.load_workbook(path, data_only=True)
    except Exception as e:                      # unreadable workbook: report, do not guess
        return [(path, "?", "?", None, None, f"unreadable: {type(e).__name__}")]
    for ws in book.worksheets:
        text, num = grid(ws)
        rows = sorted({r for r, _ in list(text) + list(num)})
        cols = sorted({c for _, c in list(text) + list(num)})
        for (r, c), stated, calc, why in across(text, num, rows, cols) + down(text, num, rows, cols):
            flags.append((path, ws.title, f"{openpyxl.utils.get_column_letter(c)}{r}", stated, calc, why))
    return flags


if __name__ == "__main__":
    files = []
    for a in map(Path, sys.argv[1:]):
        files += sorted(a.rglob("*.xlsx")) if a.is_dir() else [a]
    n = 0
    for f in files:
        for path, sheet, cell, stated, calc, why in audit(f):
            n += 1
            show = f"printed {float(stated):,.2f}  recomputed {float(calc):,.2f}" if stated is not None else ""
            print(f"{path} | {sheet}!{cell} | {show} | {why}")
    print(f"{len(files)} workbooks, {n} flags", file=sys.stderr)
