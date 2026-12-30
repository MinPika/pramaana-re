import PrameyaRE.Ex3_Settlement
import PrameyaRE.Gen.Ex3Revenue

/-!
Bridge for Example 3: the hand-written tables in `Ex3_Settlement.lean` are proved equal, cell by cell, to
`Gen.Ex3Revenue`, which a script generated from the workbook's bytes. A transcription error in any of the 70 revenue
cells, the 14 tainted flags or the 6 printed subtotal cells makes this file fail to build.
-/

namespace Ex3.Bridge
open Ex3 Hospital Classification Period Gen.Ex3Revenue

/-- The sheet row each hospital was read from. -/
def row : Hospital → Nat
  | BR001 => 2 | BR002 => 3 | BR003 => 4 | BR005 => 5 | BR006 => 6 | BR007 => 7 | MX001 => 8 | MX002 => 9
  | MX003 => 10 | BR004 => 11 | BR008 => 12 | BR009 => 13 | MX004 => 14 | MX005 => 15

def col : Period → String
  | cy2019 => "H" | cy2020 => "I" | cy2021 => "J" | cy2022 => "K" | q1_2023 => "L"

/-- Columns H–L of every hospital row are what `revenueIn` says. -/
theorem revenue_cells (h : Hospital) (y : Period) : cell (col y) (row h) = some (.num (revenueIn h y)) := by
  cases h <;> cases y <;> decide +kernel

/-- Column F of every hospital row is what `classification` says. -/
theorem tainted_flags (h : Hospital) :
    cell "F" (row h) = some (.txt (if classification h = tainted then "Y" else "N")) := by
  cases h <;> decide +kernel

/-- The printed tainted subtotal row (row 17) is what the `stated…` definitions say. -/
theorem stated_subtotal_cells :
    cell "M" 17 = some (.num statedTaintedTotal) ∧ ∀ y, cell (col y) 17 = some (.num (statedTaintedIn y)) := by
  refine ⟨by decide +kernel, fun y => ?_⟩
  cases y <;> decide +kernel

/-- No hospital row was left out: rows 2–15 are exactly the listed hospitals, and row 16 is empty. -/
theorem rows_covered : hospitals.map row = List.range' 2 14 ∧ cell "A" 16 = none := by decide +kernel

end Ex3.Bridge
