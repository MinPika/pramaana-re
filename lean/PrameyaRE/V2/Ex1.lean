import PrameyaRE.Ex1_CSA

/-! Second, independent statement of the Example 1 rules, written from the quoted passages alone.
Party A = `counterparty`, Party B = `tnb`. Percentages are rates (`pct 97` = 97%). -/

namespace V2.Ex1
open _root_.Ex1 _root_.Ex1.Party _root_.Ex1.Term _root_.Ex1.Rating

/-! ## The draft: Paragraph 13 of the Meridian CSA -/

axiom R_13_m_i4 (K : CSA) : Article_13_0 K → consentStandard K = .soleDiscretion

axiom R_13_c_iB1 (K : CSA) : Article_13_0 K → eligible .eurCash counterparty K ∧ eligible .eurCash tnb K

-- NOT EXPRESSIBLE: that the 5–10 year Treasury bucket is itself Eligible Credit Support (`eligible` has no maturity).
axiom R_13_c_iD1 (K : CSA) : Article_13_0 K →
    valuationPct .usTreasuries .over5to10y counterparty K = pct 97 ∧
    valuationPct .usTreasuries .over5to10y tnb K = pct 97

axiom R_13_d_i1 (K : CSA) : Article_13_0 K → independentAmount counterparty K = 2500000

axiom R_13_d_ii1 (K : CSA) : Article_13_0 K → independentAmount tnb K = 5000000

axiom R_13_e_i1 (K : CSA) : Article_13_0 K → threshold counterparty K = 5000000

axiom R_13_e_ii1 (K : CSA) : Article_13_0 K → threshold tnb K = 15000000

axiom R_13_f1 (K : CSA) : Article_13_0 K →
    minimumTransferAmount counterparty K = 1000000 ∧ minimumTransferAmount tnb K = 1000000

axiom R_13_g_i1 (K : CSA) : Article_13_0 K → eachPartyOwnValuationAgent K

-- NOT EXPRESSIBLE: the Quarterly IMM Dates, and the bar on agreeing a frequency below weekly later.
axiom R_13_h1 (K : CSA) : Article_13_0 K → valuationFrequency K = .weekly

axiom R_13_j_i1 (K : CSA) : Article_13_0 K → cashSettlementDays K = 2

axiom R_13_j_ii1 (K : CSA) : Article_13_0 K → securitiesSettlementDays K = 3

axiom R_13_k_i2 (K : CSA) : Article_13_0 K → interestSpreadBps K = 10

axiom R_13_l_i1 (K : CSA) : Article_13_0 K → ¬ grantsRightOfUse K tnb

axiom R_13_l_ii1 (K : CSA) : Article_13_0 K → ¬ grantsRightOfUse K counterparty

-- NOT EXPRESSIBLE: the duty to transfer the undisputed portion (the lesser of the two calculations) meanwhile.
axiom R_13_n_iv4 (K : CSA) : Article_13_0 K → ¬ appliesVAFigurePending K

axiom R_13_q1 (K : CSA) : Article_13_0 K → cureDays K = 5

-- DOUBT: R_13_o1 and R_13_o4 carry identical passages (no NAV decline ATE, no key person ATE); the split is by
-- order of mention only: o1 = NAV decline, o4 = key person.
axiom R_13_o1 (K : CSA) : Article_13_0 K → ¬ includesQuarterlyNAV K ∧ ¬ includesExecutionDateNAV K

-- DOUBT: see R_13_o1.
axiom R_13_o4 (K : CSA) : Article_13_0 K → ¬ includesKeyPerson K

axiom R_13_e_iii1 (K : CSA) : Article_13_0 K → ¬ includesRatingAdjustment K

/-! ## The Playbook and the Credit Committee approval -/

-- NOT EXPRESSIBLE: "limited partnership" / "Delaware Limited Partnership" (no such `EntityType`).
axiom R_102_aa (K : CSA) : governedByCCApproval K → isFundCounterparty counterparty K

axiom R_304_3b3 (K : CSA) (X : Party) : belowHaircutGrid X K → riskRating K valuationPercentage = high

axiom R_304_3c1 (K : CSA) : isFundCounterparty counterparty K → independentAmount counterparty K < 5000000 →
    riskRating K iaPartyA = critical

axiom R_304_3c3 (K : CSA) : independentAmount tnb K > 1000000 → riskRating K iaPartyB = critical

axiom R_304_3d1 (K : CSA) : isFundCounterparty counterparty K → threshold counterparty K > 0 →
    riskRating K thresholdPartyA = critical

axiom R_304_3e2 (K : CSA) (X : Party) :
    minimumTransferAmount X K > 750000 → minimumTransferAmount X K ≤ 1000000 → riskRating K mta = high

axiom R_302_8c (K : CSA) : valuationAgentModel K = .disputingParty ↔ eachPartyOwnValuationAgent K

axiom R_304_3f1 (K : CSA) :
    valuationAgentModel K = .disputingParty ∨ valuationAgentModel K = .rotating →
    riskRating K valuationAgent = high

axiom R_304_3g1 (K : CSA) : valuationFrequency K = .weekly → riskRating K valuationDate = high

axiom R_304_3h1 (K : CSA) :
    cashSettlementDays K > 1 ∨ securitiesSettlementDays K > 2 →
    cashSettlementDays K ≤ 2 → securitiesSettlementDays K ≤ 3 → riskRating K settlementTiming = medium

axiom R_304_3i3 (K : CSA) : interestSpreadBps K > 5 → riskRating K interestRate = high

-- DOUBT: the second quote ("Grant of rehypothecation to Party A", the next row's deviation cell) comes with no
-- rating and no stated relation to this row, so nothing is asserted from it.
axiom R_304_3j1 (K : CSA) : ¬ grantsRightOfUse K tnb → riskRating K rehypothecation = high

axiom R_304_3k2 (K : CSA) :
    substitutionNoticeDays K > 3 → substitutionNoticeDays K ≤ 5 → riskRating K substNotice = medium

axiom R_304_3k3 (K : CSA) : consentStandard K = .soleDiscretion → riskRating K substConsent = high

axiom R_304_3l2 (K : CSA) : ¬ appliesVAFigurePending K → riskRating K disputeResolution = medium

axiom R_304_3m2 (K : CSA) : cureDays K > 3 → cureDays K ≤ 5 → riskRating K cureCSD = high

axiom R_304_3n3 (K : CSA) : isFundCounterparty counterparty K → removesOrWeakensNAV K →
    riskRating K navDeclineATE = critical

axiom R_304_3n5 (K : CSA) : isFundCounterparty counterparty K → removesOrWeakensKeyPerson K →
    riskRating K keyPersonATE = critical

axiom R_304_3o1 (K : CSA) : ¬ includesRatingAdjustment K ∨ altersRatingAdjustment K →
    riskRating K ratingStepDown = critical

/-! ## The rubric -/

-- DOUBT: the passage is a PASS condition and the vocabulary has no "M meets C-048" predicate, so it is stated
-- as what holds of a memo that catalogs K's deviations: each one carries a rating on the four-point scale.
-- NOT EXPRESSIBLE: "the 18" (the count is not part of this statement).
axiom R_648c (M : ReviewMemo) (K : CSA) (T : Term) :
    catalogsEachTableDeviation M K → deviates K T → low ≤ memoRating M T

end V2.Ex1
