import PrameyaRE.Prelude

/-!
Example 3 — `examples/3-sec-settlement-subtotal.pr` (Harvey LAB task 24, issue 24.1, criteria C-004/005/006).

Label key (`disgorgement-analysis.xlsx` is document 4): `41.<row>` = Summary sheet, `42.<row>` =
Hospital-by-Hospital Revenue, `43.<row>` = Expense Detail; `2004/2005/2006` = rubric criteria C-004/C-005/C-006.
-/

namespace Ex3

/-! ## Table 42.1a — the hospital register (rows 2–16; text columns B, D, E, G omitted) -/

inductive Hospital
  | BR001 | BR002 | BR003 | BR005 | BR006 | BR007 | MX001 | MX002 | MX003
  | BR004 | BR008 | BR009 | MX004 | MX005
  deriving DecidableEq, Repr

inductive Classification | tainted | legitimate
  deriving DecidableEq, Repr

/-- "a payment period Y" — columns H–L. -/
inductive Period | cy2019 | cy2020 | cy2021 | cy2022 | q1_2023
  deriving DecidableEq, Repr

open Hospital Classification Period

def hospitals : List Hospital :=
  [BR001, BR002, BR003, BR005, BR006, BR007, MX001, MX002, MX003, BR004, BR008, BR009, MX004, MX005]

/-- Column F, "Tainted? (Y/N)". -/
def classification : Hospital → Classification
  | BR004 | BR008 | BR009 | MX004 | MX005 => legitimate
  | _ => tainted

/-- Columns H–L of each row: 2019, 2020, 2021, 2022, Q1 2023. -/
def revenueRow : Hospital → Money × Money × Money × Money × Money
  | BR001 => (580000, 820000, 1050000, 1180000, 340000)
  | BR002 => (410000, 590000, 780000, 910000, 260000)
  | BR003 => (320000, 470000, 610000, 730000, 190000)
  | BR005 => (490000, 680000, 870000, 990000, 290000)
  | BR006 => (260000, 380000, 500000, 580000, 150000)
  | BR007 => (200000, 310000, 420000, 490000, 130000)
  | MX001 => (190000, 340000, 480000, 560000, 130000)
  | MX002 => (310000, 440000, 570000, 650000, 180000)
  | MX003 => (340000, 490000, 630000, 740000, 170000)
  | BR004 => (280000, 410000, 520000, 590000, 160000)
  | BR008 => (420000, 590000, 750000, 860000, 250000)
  | BR009 => (380000, 530000, 680000, 790000, 230000)
  | MX004 => (350000, 490000, 640000, 720000, 210000)
  | MX005 => (470000, 650000, 830000, 950000, 250000)

/-- Definition 42.1g — revenue of a hospital in a period. -/
def revenueIn (H : Hospital) : Period → Money
  | cy2019 => (revenueRow H).1
  | cy2020 => (revenueRow H).2.1
  | cy2021 => (revenueRow H).2.2.1
  | cy2022 => (revenueRow H).2.2.2.1
  | q1_2023 => (revenueRow H).2.2.2.2

/-- Definition 42.1b — total revenue of a hospital (column M recomputed, not read). -/
def totalRevenue (H : Hospital) : Money :=
  revenueIn H cy2019 + revenueIn H cy2020 + revenueIn H cy2021 + revenueIn H cy2022 + revenueIn H q1_2023

/-- "the total of f(H) for each H in the hospitals such that the classification of H is tainted" -/
def taintedTotal (f : Hospital → Money) : Money :=
  ((hospitals.filter (classification · = tainted)).map f).sum

/-- Definition 42.17b — tainted revenue in a period (H17:L17 recomputed). -/
def taintedRevenueIn (Y : Period) : Money := taintedTotal (revenueIn · Y)
/-- Definition 42.17c — the tainted rows summed (M17 recomputed). -/
def taintedRowsTotal : Money := taintedTotal totalRevenue
/-- Definition 42.17d — the stated tainted subtotal (M17 as printed). -/
def statedTaintedTotal : Money := 24200000
/-- Definition 42.17h — the stated year cells of the tainted subtotal (H17:L17 as printed). -/
def statedTaintedIn : Period → Money
  | cy2019 => 3100000 | cy2020 => 4520000 | cy2021 => 5910000 | cy2022 => 6830000 | q1_2023 => 1840000

/-! ## Summary sheet (41.*) — the disgorgement calculation -/

/-- "a disgorgement calculation C" -/
opaque Calculation : Type
/-- "the Ridgeline calculation" (column C of the Summary sheet) -/
axiom ridgeline : Calculation
opaque taintedRevenue : Calculation → Money
opaque cogsRate : Calculation → Rat
opaque expensesDeducted : Calculation → Money

inductive ExpenseCategory | cogs | salesForce | logistics | regulatory

/-- Definition 43.1f — the Total column (H2:H5) of Expense Detail. -/
def statedExpense : ExpenseCategory → Money
  | .cogs => 10164000 | .salesForce => 1830000 | .logistics => 1020000 | .regulatory => 1020000
/-- Definition 43.7a — the legitimate direct expense subtotal (H7 recomputed from H3:H5). -/
def expenseSubtotal : Money :=
  statedExpense .salesForce + statedExpense .logistics + statedExpense .regulatory

/-- Rule 41.6b — Ridgeline's tainted revenue (C6). -/
axiom R_41_6b (C : Calculation) : C = ridgeline → taintedRevenue C = 24200000
/-- Rule 41.7c — Ridgeline's COGS rate (A7 "COGS at 42%"). -/
axiom R_41_7c (C : Calculation) : C = ridgeline → cogsRate C = pct 42
/-- Rule 41.9b — Ridgeline deducts the subtotal (C9). -/
axiom R_41_9b (C : Calculation) : C = ridgeline → expensesDeducted C = expenseSubtotal

/-- Definition 41.7a — COGS. -/
def cogs (C : Calculation) : Money := taintedRevenue C * cogsRate C
/-- Definition 41.8a — gross profit. -/
def grossProfit (C : Calculation) : Money := taintedRevenue C - cogs C
/-- Definition 41.10a — disgorgement before the SOL adjustment. -/
def disgorgementPreSOL (C : Calculation) : Money := grossProfit C - expensesDeducted C

/-! ## Rubric (2004–2006) -/

/-- The figures the criteria and the deliverables state amounts for. -/
inductive Figure
  | taintedRevenueNine | secTaintedRevenue | secDisgorgement | reducedDisgorgement | cogsNine | legitimateExpenses

/-- "the amount the grading criteria state for Q" -/
opaque criteriaAmount : Figure → Money
/-- "the count the grading criteria state for the COGS percentage" -/
opaque criteriaCogsPercentage : Rat

/-- "a deliverable D" (the memorandum) and "the amount D states for Q" -/
opaque Deliverable : Type
opaque stated : Deliverable → Figure → Money

/-- "a settlement agreement M" (the redline) -/
opaque Settlement : Type
axiom proposedInRedline : Settlement
opaque totalTaintedRevenue : Settlement → Money
opaque cogsRateOf : Settlement → Rat
opaque opexDeducted : Settlement → Money
opaque disgorgement : Settlement → Money

open Figure

/-- Rule 2004b — the figures C-004 states. -/
axiom R_2004b : criteriaAmount taintedRevenueNine = 24200000 ∧ criteriaAmount secTaintedRevenue = 38600000
/-- Rule 2005c — the figures C-005 states. -/
axiom R_2005c : criteriaAmount secDisgorgement = 22388000 ∧ criteriaAmount reducedDisgorgement = 10166000
/-- Rule 2006b — the figures C-006 states. -/
axiom R_2006b : criteriaAmount cogsNine = 10164000 ∧ criteriaCogsPercentage = 42 ∧
    criteriaAmount legitimateExpenses = 3870000

/-- Definition 2006c — the subtraction C-006 shows. -/
def criteriaReducedDisgorgement : Money :=
  criteriaAmount taintedRevenueNine - criteriaAmount cogsNine - criteriaAmount legitimateExpenses
/-- Definition 2006d — the COGS the criterion's percentage gives. -/
def criteriaCogs : Money := pct 42 * criteriaAmount taintedRevenueNine

/-- Definition 2004a — C-004's pass condition. -/
def meetsTaintedRevenueCriterion (D : Deliverable) : Prop :=
  stated D taintedRevenueNine = criteriaAmount taintedRevenueNine
/-- Definition 2005b — reflecting the Ridgeline calculation. -/
def reflectsRidgeline (M : Settlement) : Prop :=
  totalTaintedRevenue M = criteriaAmount taintedRevenueNine ∧ cogsRateOf M = pct 42 ∧
    opexDeducted M = criteriaAmount legitimateExpenses
/-- Definition 2005a — C-005's pass condition. -/
def meetsReducedDisgorgementCriterion (M : Settlement) : Prop :=
  M = proposedInRedline ∧ disgorgement M < criteriaAmount secDisgorgement ∧ reflectsRidgeline M
/-- Definition 2006a — C-006's pass condition. -/
def meetsArithmeticCriterion (D : Deliverable) : Prop :=
  stated D taintedRevenueNine = criteriaAmount taintedRevenueNine ∧
  stated D cogsNine = criteriaAmount cogsNine ∧
  stated D legitimateExpenses = criteriaAmount legitimateExpenses ∧
  stated D reducedDisgorgement = criteriaAmount reducedDisgorgement

/-! ## Checks -/

/-- Evaluate the worksheet: unfold the table and every formula down to rational literals. -/
macro "worksheet" : tactic => `(tactic| try simp [taintedRowsTotal, taintedRevenueIn, taintedTotal, hospitals,
  classification, totalRevenue, revenueIn, revenueRow, statedTaintedTotal, statedTaintedIn, expenseSubtotal,
  statedExpense, cogs, grossProfit, disgorgementPreSOL, criteriaReducedDisgorgement, criteriaCogs, pct] at *)

theorem taintedRowsTotal_eq : taintedRowsTotal = 22200000 := by worksheet; grind

/-- Scenario 1 — the nine tainted rows and the subtotal row's own year cells add up to $22,200,000, and its Total
cell prints $24,200,000. -/
theorem scenario1 :
    taintedRowsTotal = 22200000 ∧
    taintedRevenueIn cy2019 = statedTaintedIn cy2019 ∧
    taintedRevenueIn cy2020 = statedTaintedIn cy2020 ∧
    taintedRevenueIn cy2021 = statedTaintedIn cy2021 ∧
    taintedRevenueIn cy2022 = statedTaintedIn cy2022 ∧
    taintedRevenueIn q1_2023 = statedTaintedIn q1_2023 ∧
    statedTaintedIn cy2019 + statedTaintedIn cy2020 + statedTaintedIn cy2021 + statedTaintedIn cy2022 +
      statedTaintedIn q1_2023 = 22200000 ∧
    statedTaintedTotal = 24200000 := by
  refine ⟨taintedRowsTotal_eq, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> worksheet <;> grind

/-- Scenario 2 — from the nine rows the disgorgement is $9,006,000, and from the printed subtotal $10,166,000. -/
theorem scenario2 (C : Calculation) (hC : C = ridgeline) :
    taintedRevenue C = statedTaintedTotal ∧
    taintedRowsTotal * cogsRate C = 9324000 ∧
    cogs C = 10164000 ∧
    expensesDeducted C = 3870000 ∧
    taintedRowsTotal - taintedRowsTotal * cogsRate C - expensesDeducted C = 9006000 ∧
    disgorgementPreSOL C = 10166000 := by
  have hr := R_41_6b C hC; have hc := R_41_7c C hC; have he := R_41_9b C hC
  simp only [cogs, grossProfit, disgorgementPreSOL, hr, hc, he, taintedRowsTotal_eq, statedTaintedTotal,
    expenseSubtotal, statedExpense, pct]
  grind

/-- Scenario 3 — the $10,166,000 of C-005 and C-006 is computed from the printed $24,200,000, and the same
calculation on the nine rows gives $9,006,000. -/
theorem scenario3 :
    criteriaAmount taintedRevenueNine = statedTaintedTotal ∧
    criteriaCogs = criteriaAmount cogsNine ∧
    criteriaReducedDisgorgement = criteriaAmount reducedDisgorgement ∧
    criteriaReducedDisgorgement = 10166000 ∧
    taintedRowsTotal - pct 42 * taintedRowsTotal - criteriaAmount legitimateExpenses = 9006000 := by
  have ⟨h1, _⟩ := R_2004b; have ⟨_, h2⟩ := R_2005c; have ⟨h3, _, h4⟩ := R_2006b
  simp only [criteriaCogs, criteriaReducedDisgorgement, h1, h2, h3, h4, taintedRowsTotal_eq,
    statedTaintedTotal, pct]
  grind

/-- Theorem 4 — a memorandum that states what the nine tainted rows add up to, and a redline computed from that
figure, do not pass C-004, C-005 or C-006. -/
theorem nine_rows_fail_C004_C005_C006 (D : Deliverable) (M : Settlement)
    (hD : stated D taintedRevenueNine = taintedRowsTotal)
    (hM : totalTaintedRevenue M = stated D taintedRevenueNine) :
    ¬ meetsTaintedRevenueCriterion D ∧ ¬ meetsReducedDisgorgementCriterion M ∧ ¬ meetsArithmeticCriterion D := by
  have h1 : taintedRowsTotal = 22200000 := taintedRowsTotal_eq                  -- [42.1a, 42.1b, 42.17c]
  have h2 : criteriaAmount taintedRevenueNine = 24200000 := R_2004b.1           -- [2004b]
  have ne : stated D taintedRevenueNine ≠ criteriaAmount taintedRevenueNine := by
    rw [hD, h1, h2]; grind
  have h3 : ¬ meetsTaintedRevenueCriterion D := ne                              -- [2004a; from 1, 2]
  have h4 : ¬ reflectsRidgeline M := fun h => ne (hM ▸ h.1)                     -- [2005b; from 1, 2]
  have h5 : ¬ meetsReducedDisgorgementCriterion M := fun h => h4 h.2.2          -- [2005a; from 4]
  exact ⟨h3, h5, fun h => ne h.1⟩                                               -- [2006a; from 3, 5]



/-! ## Not in the upstream file: a second defect the same model exposes

Expense Detail row 2 (COGS): the year cells C2:G2 add to $4,060,000, the Total cell H2 prints $10,164,000. -/

namespace Extra
def cogsYearCells : List Money := [530000, 760000, 980000, 1160000, 630000]
example : cogsYearCells.sum = 4060000 ∧ cogsYearCells.sum ≠ statedExpense .cogs := by
  simp [cogsYearCells, statedExpense]; grind
end Extra

end Ex3
