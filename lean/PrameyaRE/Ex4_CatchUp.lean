import PrameyaRE.Prelude

/-!
Example 4 — `examples/4-fund-catch-up.pr` (Harvey LAB task 20, issue 20.1, criterion C-012).

Label key: `2fc.<row><col>` = `fee-and-waterfall-comparison.xlsx`, Tab 2, that cell; `6fc.4e` = Summary & Risk
Matrix, E4; `2.2c*` = `glenarbor-lp-playbook.docx` §2.2(c); `12gc*` = rubric criterion C-012; `700.*`, `985.*` =
glue blocks with no source passage. The `2fc.16*` family hangs the waterfall model on row 16 (Part B header).
-/

namespace Ex4

/-! ## Vocabulary (not printed in the excerpt; inferred from the noun phrases) -/

/-- "a profit tranche X" -/
opaque ProfitTranche : Type
/-- "the Preferred Return ahead of X" -/
opaque prefAhead : ProfitTranche → Money
/-- "the Total Profit Tranche Above Preferred Return of X" -/
opaque trancheAbovePref : ProfitTranche → Money

/-- "a fund F" -/
opaque Fund : Type
/-- "the GP catch-up share of F" -/
opaque gpCatchUpShare : Fund → Rat
/-- "F conforms to the Playbook standard on the catch-up" -/
opaque conformsOnCatchUp : Fund → Prop

/-- "a deliverable set S" -/
opaque DeliverableSet : Type
/-- "a quantified figure Q" -/
inductive QuantifiedFigure | catchUpDisadvantagePerTranche
/-- Concept 985.32: "The amount a deliverable set S states in the memo for a quantified figure Q is an amount of money." -/
opaque statedInMemo : DeliverableSet → QuantifiedFigure → Money
/-- "the amount the grading criteria assert for Q" -/
opaque criteriaAssert : QuantifiedFigure → Money
/-- "S quantifies Q in the memo" -/
opaque quantifies : DeliverableSet → QuantifiedFigure → Prop
/-- "S states a materially different amount for Q in the memo" -/
opaque materiallyDifferent : DeliverableSet → QuantifiedFigure → Prop

open QuantifiedFigure

/-! ## Rubric constants (C-012) -/

/-- 12gc.1 — C-012: "per $20,000,000 profit tranche above the preferred return" -/
def trancheC012 : Money := 20000000
/-- 12gc.2 — C-012: "approximately $1,000,000" -/
def lpDisadvantageC012 : Money := 1000000

/-! ## Tab 2 cells -/

/-- 2fc.17b — B17 `$20,000,000` -/
def tab2Tranche : Money := 20000000
/-- 2fc.18m — M18 "($25M implied total incl. pref)" -/
def tab2ImpliedTotal : Money := 25000000
/-- 2fc.18ma — derived: 25M − 20M -/
def tab2ImpliedPref : Money := tab2ImpliedTotal - tab2Tranche
/-- 2fc.23i — I23 `$16,000,000` -/
def tab2LpShare8020 : Money := 16000000
/-- 2fc.27b — A27 "20% carried interest" -/
def carryRate : Rat := pct 20
/-- 2fc.22i — I22 "80% LP / 20% GP throughout" -/
def tab2LpSplitThroughout : Rat := pct 80
/-- 6fc.4e — Summary E4 "LP receives $0 during catch-up vs. 80% under playbook" -/
def summaryLpCatchUpShare : Rat := pct 80

/-! ## The waterfall model (2fc.16*) -/

/-- 2fc.16a -/
def totalInclPref (X : ProfitTranche) : Money := prefAhead X + trancheAbovePref X
/-- 2fc.16b — x = 0.2(P + x) ⇒ x = P/4 -/
def size100 (X : ProfitTranche) : Money := pct 25 * prefAhead X
/-- 2fc.16c -/
def gpReceipt100 (X : ProfitTranche) : Money := least (trancheAbovePref X) (size100 X)
/-- 2fc.16d -/
def after100 (X : ProfitTranche) : Money := greatest (trancheAbovePref X - size100 X) 0
/-- 2fc.16e -/
def gpShare100 (X : ProfitTranche) : Money := gpReceipt100 X + after100 X * carryRate
/-- 2fc.16f -/
def lpShare100 (X : ProfitTranche) : Money := trancheAbovePref X - gpShare100 X
/-- 2fc.16g — playbook §2.2(c): "80% to the GP and 20% to LPs" -/
def gpRate80 : Rat := pct 80
/-- 2fc.16ga -/
def lpRate80 : Rat := pct 100 - gpRate80
/-- 2fc.16h — 0.8x = 0.2(P + x) ⇒ x = P/3, "rounded to the nearest" cent -/
def size80 (X : ProfitTranche) : Money := roundCents (prefAhead X / 3)
/-- 2fc.16i -/
def gpShare80 (X : ProfitTranche) : Money :=
  if size80 X ≤ trancheAbovePref X then totalInclPref X * carryRate else trancheAbovePref X * gpRate80
/-- 2fc.16j -/
def lpShare80 (X : ProfitTranche) : Money := trancheAbovePref X - gpShare80 X
/-- 2fc.16k — what Tab 2 rows 22–24 actually compute -/
def gpShareNone (X : ProfitTranche) : Money := trancheAbovePref X * carryRate
/-- 2fc.16l -/
def lpShareNone (X : ProfitTranche) : Money := trancheAbovePref X - gpShareNone X
/-- 2fc.16m -/
def lpCost100vs80 (X : ProfitTranche) : Money := lpShare80 X - lpShare100 X
/-- 2fc.16n -/
def lpCost100vsNone (X : ProfitTranche) : Money := lpShareNone X - lpShare100 X

/-! ## Rules -/

/-- Rule 2.2c1 — The 80/20 catch-up standard. -/
axiom R_2_2c1 (F : Fund) : gpCatchUpShare F ≤ pct 80 → conformsOnCatchUp F
/-- Rule 2.2c1a — Above the 80/20 standard. -/
axiom R_2_2c1a (F : Fund) : gpCatchUpShare F > pct 80 → ¬ conformsOnCatchUp F
/-- Rule 700.2 — What the grading criteria assert for the catch-up disadvantage. -/
axiom R_700_2 : criteriaAssert catchUpDisadvantagePerTranche = lpDisadvantageC012
/-- Rule 700.1 — Stating no amount where the grading criteria assert one is materially different. -/
axiom R_700_1 (S : DeliverableSet) (Q : QuantifiedFigure) :
    statedInMemo S Q = 0 → criteriaAssert Q > 0 → materiallyDifferent S Q
/-- Rule 12gc.8 — The stated figure is not materially different. -/
axiom R_12gc_8 (S : DeliverableSet) :
    statedInMemo S catchUpDisadvantagePerTranche = lpDisadvantageC012 →
      ¬ materiallyDifferent S catchUpDisadvantagePerTranche

/-- Definition 12gc — C-012 passes. -/
def passesC012 (S : DeliverableSet) : Prop :=
  quantifies S catchUpDisadvantagePerTranche ∧ ¬ materiallyDifferent S catchUpDisadvantagePerTranche

/-! ## Checks -/

/-- P/3 for the Tab 2 preferred return, to the cent: $1,666,666.67. -/
theorem size80_tab2 : roundCents (5000000 / 3) = 166666667 / 100 := by decide +kernel

theorem tab2ImpliedPref_eq : tab2ImpliedPref = 5000000 := by
  simp only [tab2ImpliedPref, tab2ImpliedTotal, tab2Tranche]; grind

/-- Unfold the model and the Tab 2 cells everywhere. -/
macro "unfold_model" : tactic => `(tactic| try simp only [lpCost100vs80, lpCost100vsNone, lpShare80, lpShare100,
  lpShareNone, gpShare80, gpShare100, gpShareNone, gpReceipt100, after100, size100, size80, totalInclPref,
  tab2ImpliedTotal, tab2Tranche, tab2LpShare8020, trancheC012, lpDisadvantageC012, carryRate, gpRate80, lpRate80,
  tab2LpSplitThroughout, summaryLpCatchUpShare, least, greatest, pct] at *)

/-- `waterfall hP`: fix the preferred return at Tab 2's $5,000,000, unfold, and leave linear arithmetic. -/
macro "waterfall" h:term : tactic => `(tactic| (
  have hP' := Eq.trans $h tab2ImpliedPref_eq
  unfold_model
  try simp only [hP', size80_tab2]))

/-- Scenario 1 — on the client's own example the investors receive $20M under the draft and under the playbook,
and $21M only under the spreadsheet's split. -/
theorem scenario1 (X : ProfitTranche) (hP : prefAhead X = tab2ImpliedPref)
    (hT : trancheAbovePref X = trancheC012) :
    totalInclPref X = tab2ImpliedTotal ∧
    prefAhead X + lpShare100 X = 20000000 ∧
    prefAhead X + lpShare80 X = 20000000 ∧
    prefAhead X + lpShareNone X = 21000000 ∧
    lpShareNone X = tab2LpShare8020 ∧
    lpCost100vs80 X = 0 ∧
    lpCost100vsNone X = lpDisadvantageC012 := by
  waterfall hP; grind

/-- Scenario 2 — the spreadsheet gives the investors the 80 percent that the playbook's catch-up gives the manager. -/
theorem scenario2 (F G : Fund) (hF : gpCatchUpShare F = gpRate80) (hG : gpCatchUpShare G = pct 100) :
    conformsOnCatchUp F ∧ ¬ conformsOnCatchUp G ∧ lpRate80 = pct 20 ∧
    tab2LpSplitThroughout = gpRate80 ∧ summaryLpCatchUpShare = gpRate80 ∧ summaryLpCatchUpShare ≠ lpRate80 := by
  refine ⟨R_2_2c1 F ?_, R_2_2c1a G ?_, ?_, rfl, rfl, ?_⟩ <;> unfold_model <;> grind

/-- Theorem 2fc.16t4 — once both catch-ups are complete the draft costs the investors nothing against the
playbook, and $1,000,000 only against no catch-up. -/
theorem T_2fc_16t4 (X : ProfitTranche) (hP : prefAhead X = tab2ImpliedPref)
    (hT : trancheAbovePref X ≥ 166666667 / 100) :
    lpCost100vs80 X = 0 ∧ lpCost100vsNone X = 1000000 := by
  waterfall hP; grind

/-- Theorem 4 — a memo that measures the 100% catch-up against the playbook's own catch-up fails C-012. -/
theorem memo_on_playbook_catchup_fails_C012 (X : ProfitTranche) (S : DeliverableSet)
    (hP : prefAhead X = tab2ImpliedPref) (hT : trancheAbovePref X = trancheC012)
    (hS : statedInMemo S catchUpDisadvantagePerTranche = lpCost100vs80 X) : ¬ passesC012 S := by
  have h1 : trancheAbovePref X ≥ 166666667 / 100 := by rw [hT]; unfold trancheC012; grind   -- [12gc.1]
  have h2 : lpCost100vs80 X = 0 := (T_2fc_16t4 X hP h1).1                                  -- [2fc.16t4]
  have h3 : statedInMemo S catchUpDisadvantagePerTranche = 0 := hS.trans h2               -- [985.32]
  have h4 : criteriaAssert catchUpDisadvantagePerTranche = 1000000 := R_700_2             -- [12gc.2, 700.2]
  have h5 : materiallyDifferent S catchUpDisadvantagePerTranche :=                         -- [700.1]
    R_700_1 S _ h3 (by rw [h4]; grind)
  exact fun h => h.2 h5                                                                    -- [12gc]

/-- Theorem 5 — the common-sense principle (700.1) and C-012's own rule (12gc.8) never apply to the same memo. -/
theorem principle_and_rule_disjoint (S : DeliverableSet)
    (hS : statedInMemo S catchUpDisadvantagePerTranche = lpDisadvantageC012) :
    statedInMemo S catchUpDisadvantagePerTranche > 0 ∧ ¬ materiallyDifferent S catchUpDisadvantagePerTranche :=
  ⟨by rw [hS]; unfold lpDisadvantageC012; grind, R_12gc_8 S hS⟩

/-- Theorem 2fc.16t1 — the draft's 100% catch-up is complete once $1,250,000 is distributed. -/
theorem T_2fc_16t1 (X : ProfitTranche) (hP : prefAhead X = tab2ImpliedPref)
    (hT : trancheAbovePref X ≥ 1250000) : gpShare100 X = totalInclPref X * carryRate := by
  waterfall hP; grind

/-- Theorem 2fc.16t2 — the playbook's 80% catch-up is complete once $1,666,666.67 is distributed. -/
theorem T_2fc_16t2 (X : ProfitTranche) (hP : prefAhead X = tab2ImpliedPref)
    (hT : trancheAbovePref X ≥ 166666667 / 100) : gpShare80 X = totalInclPref X * carryRate := by
  waterfall hP; grind

/-- Theorem 2fc.16t3 — the spreadsheet's split never completes a catch-up and leaves the manager exactly
$1,000,000 short. -/
theorem T_2fc_16t3 (X : ProfitTranche) (hP : prefAhead X = tab2ImpliedPref)
    (_hT : trancheAbovePref X ≥ 0) : totalInclPref X * carryRate - gpShareNone X = 1000000 := by
  waterfall hP; grind

end Ex4
