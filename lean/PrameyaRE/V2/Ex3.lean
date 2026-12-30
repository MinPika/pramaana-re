import PrameyaRE.Ex3_Settlement

/-! Second, independent statement of the Example 3 rules, written from the quoted passages alone.
Rates are fractions (`pct 42` = 42%); `criteriaCogsPercentage` is the stated number of percent (42). -/

namespace V2.Ex3
open _root_.Ex3 _root_.Ex3.Hospital _root_.Ex3.Classification _root_.Ex3.Period _root_.Ex3.Figure

axiom R_41_7c (C : Calculation) : C = ridgeline → cogsRate C = pct 42

-- NOT EXPRESSIBLE: that Expense Detail H7 prints 3,870,000 (the vocabulary only has the recomputed subtotal).
axiom R_41_9b (C : Calculation) : C = ridgeline → expensesDeducted C = 3870000

-- NOT EXPRESSIBLE: "based on the 9 tainted hospital contracts" beyond the choice of figure.
axiom R_2004b : criteriaAmount taintedRevenueNine = 24200000 ∧ criteriaAmount secTaintedRevenue = 38600000

-- NOT EXPRESSIBLE: "approximately".
axiom R_2005c : criteriaAmount secDisgorgement = 22388000 ∧ criteriaAmount reducedDisgorgement = 10166000

axiom R_2006b :
    criteriaAmount taintedRevenueNine = 24200000 ∧ criteriaAmount cogsNine = 10164000 ∧
    criteriaCogsPercentage = 42 ∧ criteriaAmount legitimateExpenses = 3870000 ∧
    criteriaAmount reducedDisgorgement = 10166000

end V2.Ex3
