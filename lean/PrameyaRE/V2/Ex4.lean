import PrameyaRE.Ex4_CatchUp

/-! Second, independent statement of the Example 4 rules, written from the quoted passages alone.
Shares are fractions (`pct 80` = 80%). -/

namespace V2.Ex4
open _root_.Ex4 _root_.Ex4.QuantifiedFigure

-- NOT EXPRESSIBLE: "until the GP has received, in the aggregate, 20% of cumulative net profits".
axiom R_2_2c1 (F : Fund) : conformsOnCatchUp F → gpCatchUpShare F = pct 80

-- NOT EXPRESSIBLE: "material LP disadvantage" (stated as not conforming to the standard on the catch-up).
axiom R_2_2c1a (F : Fund) : gpCatchUpShare F = pct 100 → ¬ conformsOnCatchUp F

-- DOUBT: the passage is C-012's PASS condition, which `passesC012` already defines; what is left to state is
-- the amount the criterion asserts and that a memo quantifying exactly that amount passes.
-- NOT EXPRESSIBLE: "approximately" (no tolerance); "per $20,000,000 profit tranche" is carried by the figure.
axiom R_700_2 (S : DeliverableSet) :
    criteriaAssert catchUpDisadvantagePerTranche = 1000000 ∧
    (quantifies S catchUpDisadvantagePerTranche → statedInMemo S catchUpDisadvantagePerTranche = 1000000 →
      passesC012 S)

-- DOUBT: the FAIL clause ("missing or materially different") is the negation of `passesC012` as defined, a
-- tautology, so only the asserted amount is stated.
axiom R_12gc_8 : criteriaAssert catchUpDisadvantagePerTranche = 1000000

end V2.Ex4
