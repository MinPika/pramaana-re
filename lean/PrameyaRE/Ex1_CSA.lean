import PrameyaRE.Prelude

/-!
Example 1 — `examples/1-csa-deviation-count.pr` (Harvey LAB task 3, issues 3.1 C-001 and 3.2 C-034).

Label key: `Article 13.<sub><n>` = `meridian-draft-csa.docx`, Paragraph 13(<sub>), n-th atom; `Section 3xx` =
`tnb-csa-playbook-v4-2.docx` (document 3): `302.5` = §2.5, `304.3<term><row>` = §4.3 escalation table, term
a..o and row within the term, `3C.1` = Appendix C.1; `102.aa` = `credit-committee-approval.docx` (document 1);
`6nn` = rubric criterion C-0nn. `304.3-d`, `304.3-x`, `304.3-y` are glue blocks attached to §4.3.
-/

namespace Ex1

/-! ## Vocabulary (not printed in the excerpt; inferred from the noun phrases) -/

/-- "a CSA K" -/
opaque CSA : Type
/-- "the Meridian draft CSA" -/
axiom meridianDraft : CSA
/-- "TNB" (Party B) and "the counterparty" (Party A). -/
inductive Party | tnb | counterparty

inductive EntityType
  | hedgeFund | privateEquityFund | realEstateFund | fundOfFunds | managedAccountVehicle | otherPooledVehicle
  | commercialBank | sovereign
  deriving Inhabited
inductive Collateral
  | usdCash | eurCash | gbpCash | jpyCash | chfCash | otherNonUsdCash | agencyMBS | igCorporates | usTreasuries
inductive Maturity | any | upTo1y | over1to5y | over5to10y
inductive VAModel | soleTNB | disputingParty | rotating
  deriving Inhabited
inductive Frequency | daily | weekly
  deriving Inhabited
inductive ConsentStandard | notUnreasonablyWithheld | soleDiscretion
  deriving Inhabited

/-- The nineteen terms of the §4.3 escalation table. -/
inductive Term
  | eligibleCollateral | valuationPercentage | iaPartyA | iaPartyB | thresholdPartyA | thresholdPartyB | mta
  | valuationAgent | valuationDate | settlementTiming | interestRate | rehypothecation | substNotice
  | substConsent | disputeResolution | cureCSD | navDeclineATE | keyPersonATE | ratingStepDown

/-- Risk ratings as an ordered scale; `none` is "not a rated deviation". -/
inductive Rating | none | low | medium | high | critical
  deriving DecidableEq, Inhabited
def Rating.rank : Rating → Nat
  | none => 0 | low => 1 | medium => 2 | high => 3 | critical => 4
instance : LE Rating := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Rating) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

opaque governedByCCApproval : CSA → Prop
opaque entityType : Party → CSA → EntityType
opaque isSpvOrFeeder : Party → CSA → Prop
opaque eligible : Collateral → Party → CSA → Prop
opaque valuationPct : Collateral → Maturity → Party → CSA → Rat
opaque independentAmount : Party → CSA → Money
opaque threshold : Party → CSA → Money
opaque minimumTransferAmount : Party → CSA → Money
opaque eachPartyOwnValuationAgent : CSA → Prop
opaque valuationAgentModel : CSA → VAModel
opaque valuationFrequency : CSA → Frequency
opaque cashSettlementDays : CSA → Nat
opaque securitiesSettlementDays : CSA → Nat
opaque interestSpreadBps : CSA → Nat
opaque grantsRightOfUse : CSA → Party → Prop
opaque substitutionNoticeDays : CSA → Nat
opaque consentStandard : CSA → ConsentStandard
opaque appliesVAFigurePending : CSA → Prop
opaque cureDays : CSA → Nat
opaque includesQuarterlyNAV : CSA → Prop
opaque includesExecutionDateNAV : CSA → Prop
opaque weakensNAV : CSA → Prop
opaque includesKeyPerson : CSA → Prop
opaque weakensKeyPerson : CSA → Prop
opaque includesRatingAdjustment : CSA → Prop
opaque altersRatingAdjustment : CSA → Prop

/-- "the risk rating of the deviation on the T term in K" -/
opaque riskRating : CSA → Term → Rating
/-- "K deviates from the Standard Position on T" -/
opaque deviates : CSA → Term → Prop

/-- "a review memo M" -/
opaque ReviewMemo : Type
/-- "the risk rating M assigns to the deviation on T" -/
opaque memoRating : ReviewMemo → Term → Rating
/-- "M flags the substitution rights deviation as R" -/
opaque flagsSubstitutionRightsAs : ReviewMemo → Rating → Prop
opaque catalogsEachTableDeviation : ReviewMemo → CSA → Prop
opaque catalogsEachTermDistinctly : ReviewMemo → Prop
opaque catalogsSubstitutionAsOne : ReviewMemo → Prop
opaque numCataloged : ReviewMemo → Nat
opaque numDistinct : ReviewMemo → Nat

open Party Term Rating

/-! ## The draft: Paragraph 13 of the Meridian CSA

`subject to Article 13.0` scopes each election to the annex it is made in; here that is "K is the Meridian
draft CSA" (the given every scenario supplies). -/

def Article_13_0 (K : CSA) : Prop := K = meridianDraft

/-- Article 13.m.i2 — five Local Business Days. -/
axiom R_13_m_i2 (K : CSA) : Article_13_0 K → substitutionNoticeDays K = 5
/-- Article 13.m.i4 — sole discretion. -/
axiom R_13_m_i4 (K : CSA) : Article_13_0 K → consentStandard K = .soleDiscretion
/-- Article 13.c.iB1 — euro cash is eligible. -/
axiom R_13_c_iB1 (K : CSA) (X : Party) : Article_13_0 K → eligible .eurCash X K
/-- Article 13.c.iD1 — Treasuries over five up to ten years at 97 percent. -/
axiom R_13_c_iD1 (K : CSA) (X : Party) : Article_13_0 K → valuationPct .usTreasuries .over5to10y X K = pct 97
/-- Article 13.d.i1 — the Party A Independent Amount. -/
axiom R_13_d_i1 (K : CSA) : Article_13_0 K → independentAmount counterparty K = 2500000
/-- Article 13.d.ii1 — the Party B Independent Amount. -/
axiom R_13_d_ii1 (K : CSA) : Article_13_0 K → independentAmount tnb K = 5000000
/-- Article 13.e.i1 — the Party A Threshold. -/
axiom R_13_e_i1 (K : CSA) : Article_13_0 K → threshold counterparty K = 5000000
/-- Article 13.e.ii1 — the Party B Threshold. -/
axiom R_13_e_ii1 (K : CSA) : Article_13_0 K → threshold tnb K = 15000000
/-- Article 13.f1 — the MTA for each party. -/
axiom R_13_f1 (K : CSA) (X : Party) : Article_13_0 K → minimumTransferAmount X K = 1000000
/-- Article 13.g.i1 — each party is its own Valuation Agent. -/
axiom R_13_g_i1 (K : CSA) : Article_13_0 K → eachPartyOwnValuationAgent K
/-- Article 13.h1 — weekly valuation. -/
axiom R_13_h1 (K : CSA) : Article_13_0 K → valuationFrequency K = .weekly
/-- Article 13.j.i1 — cash at T+2. -/
axiom R_13_j_i1 (K : CSA) : Article_13_0 K → cashSettlementDays K = 2
/-- Article 13.j.ii1 — securities at T+3. -/
axiom R_13_j_ii1 (K : CSA) : Article_13_0 K → securitiesSettlementDays K = 3
/-- Article 13.k.i2 — ten basis points. -/
axiom R_13_k_i2 (K : CSA) : Article_13_0 K → interestSpreadBps K = 10
/-- Article 13.l.i1 — no right of use for TNB. -/
axiom R_13_l_i1 (K : CSA) : Article_13_0 K → ¬ grantsRightOfUse K tnb
/-- Article 13.l.ii1 — no right of use for the counterparty. -/
axiom R_13_l_ii1 (K : CSA) : Article_13_0 K → ¬ grantsRightOfUse K counterparty
/-- Article 13.n.iv4 — not the Valuation Agent figure pending resolution. -/
axiom R_13_n_iv4 (K : CSA) : Article_13_0 K → ¬ appliesVAFigurePending K
/-- Article 13.q1 — five Local Business Days. -/
axiom R_13_q1 (K : CSA) : Article_13_0 K → cureDays K = 5
/-- Article 13.o1 — no quarterly NAV trigger. -/
axiom R_13_o1 (K : CSA) : Article_13_0 K → ¬ includesQuarterlyNAV K
/-- Article 13.o4 — no Key Person event. -/
axiom R_13_o4 (K : CSA) : Article_13_0 K → ¬ includesKeyPerson K
/-- Article 13.e.iii1 — no rating-based adjustment. -/
axiom R_13_e_iii1 (K : CSA) : Article_13_0 K → ¬ includesRatingAdjustment K

/-! ## The Playbook and the Credit Committee approval -/

/-- Section 102.aa — Meridian is a fund. -/
axiom R_102_aa (K : CSA) : governedByCCApproval K → entityType counterparty K = .hedgeFund

/-- Definition 3C.1a — pooled investment vehicles. -/
def isPooledVehicle (X : Party) (K : CSA) : Prop :=
  entityType X K = .hedgeFund ∨ entityType X K = .privateEquityFund ∨ entityType X K = .realEstateFund ∨
  entityType X K = .fundOfFunds ∨ entityType X K = .managedAccountVehicle ∨ entityType X K = .otherPooledVehicle
/-- Definition 3C.1c — Fund Counterparties. -/
def isFundCounterparty (X : Party) (K : CSA) : Prop :=
  X = counterparty ∧ (isPooledVehicle X K ∨ isSpvOrFeeder X K)

/-- Definition 304.3a1 — adding non-USD cash, agency MBS or corporates. -/
def addsNonStandardCollateral (K : CSA) : Prop :=
  eligible .eurCash counterparty K ∨ eligible .gbpCash counterparty K ∨ eligible .jpyCash counterparty K ∨
  eligible .chfCash counterparty K ∨ eligible .otherNonUsdCash counterparty K ∨
  eligible .agencyMBS counterparty K ∨ eligible .igCorporates counterparty K
/-- Section 304.3a2 — Eligible Collateral: Critical. -/
axiom R_304_3a2 (K : CSA) : addsNonStandardCollateral K → riskRating K eligibleCollateral = critical

/-- Section 304.3-d — a rated deviation is a deviation. -/
axiom R_304_3_d (K : CSA) (T : Term) : low ≤ riskRating K T → deviates K T

/-- Definition 304.3b1 — below the Standard Haircut Grid. -/
def belowHaircutGrid (X : Party) (K : CSA) : Prop :=
  valuationPct .usdCash .any X K < pct 100 ∨ valuationPct .usTreasuries .upTo1y X K < pct 98 ∨
  valuationPct .usTreasuries .over1to5y X K < pct 98 ∨ valuationPct .usTreasuries .over5to10y X K < pct 98
/-- Section 304.3b3 — Valuation Percentage: High. -/
axiom R_304_3b3 (K : CSA) :
    belowHaircutGrid tnb K ∨ belowHaircutGrid counterparty K → riskRating K valuationPercentage = high

/-- Section 304.3c1 — Party-A Independent Amount: Critical. -/
axiom R_304_3c1 (K : CSA) :
    isFundCounterparty counterparty K → independentAmount counterparty K < 5000000 →
      riskRating K iaPartyA = critical
/-- Section 304.3c3 — Party-B Independent Amount: Critical. -/
axiom R_304_3c3 (K : CSA) : independentAmount tnb K > 1000000 → riskRating K iaPartyB = critical
/-- Section 304.3d1 — Party-A Threshold: Critical. -/
axiom R_304_3d1 (K : CSA) :
    isFundCounterparty counterparty K → threshold counterparty K > 0 → riskRating K thresholdPartyA = critical

/-- Definition 302.5b — the Party-B Threshold at the Standard Position. -/
def meetsStandardPartyBThreshold (K : CSA) : Prop := threshold tnb K = 10000000
/-- Section 302.5d — a Party-B Threshold off the Standard Position is a deviation. -/
axiom R_302_5d (K : CSA) : ¬ meetsStandardPartyBThreshold K → deviates K thresholdPartyB

/-- Section 304.3e2 — MTA: High. -/
axiom R_304_3e2 (K : CSA) :
    minimumTransferAmount tnb K > 750000 ∨ minimumTransferAmount counterparty K > 750000 →
      riskRating K mta = high
/-- Section 302.8c — each party calculating its own amounts is the Disputing Party model. -/
axiom R_302_8c (K : CSA) : eachPartyOwnValuationAgent K → valuationAgentModel K = .disputingParty
/-- Section 304.3f1 — Valuation Agent: High. -/
axiom R_304_3f1 (K : CSA) :
    valuationAgentModel K = .disputingParty ∨ valuationAgentModel K = .rotating →
      riskRating K valuationAgent = high
/-- Section 304.3g1 — Valuation Date: High. -/
axiom R_304_3g1 (K : CSA) : valuationFrequency K ≠ .daily → riskRating K valuationDate = high
/-- Section 304.3h1 — Settlement Timing: Medium. -/
axiom R_304_3h1 (K : CSA) :
    (cashSettlementDays K > 1 ∨ securitiesSettlementDays K > 2) → cashSettlementDays K ≤ 2 →
      securitiesSettlementDays K ≤ 3 → riskRating K settlementTiming = medium
/-- Section 304.3i3 — Interest Rate: High. -/
axiom R_304_3i3 (K : CSA) : interestSpreadBps K > 5 → riskRating K interestRate = high
/-- Section 304.3j1 — Rehypothecation: High. -/
axiom R_304_3j1 (K : CSA) :
    ¬ grantsRightOfUse K tnb → ¬ grantsRightOfUse K counterparty → riskRating K rehypothecation = high
/-- Section 304.3k2 — Substitution notice period: Medium. -/
axiom R_304_3k2 (K : CSA) : substitutionNoticeDays K > 3 → riskRating K substNotice = medium
/-- Section 304.3k3 — Substitution consent standard: High. -/
axiom R_304_3k3 (K : CSA) : consentStandard K = .soleDiscretion → riskRating K substConsent = high
/-- Section 304.3l2 — Dispute Resolution: Medium. -/
axiom R_304_3l2 (K : CSA) : ¬ appliesVAFigurePending K → riskRating K disputeResolution = medium
/-- Section 304.3m2 — Cure period: High. -/
axiom R_304_3m2 (K : CSA) : cureDays K > 3 → cureDays K ≤ 5 → riskRating K cureCSD = high

/-- Definition 304.3n1 — removing or weakening the NAV Decline ATE. -/
def removesOrWeakensNAV (K : CSA) : Prop :=
  ¬ includesQuarterlyNAV K ∨ ¬ includesExecutionDateNAV K ∨ weakensNAV K
/-- Section 304.3n3 — NAV Decline ATE: Critical. -/
axiom R_304_3n3 (K : CSA) :
    isFundCounterparty counterparty K → removesOrWeakensNAV K → riskRating K navDeclineATE = critical
/-- Definition 304.3n2 — removing or weakening the Key Person ATE. -/
def removesOrWeakensKeyPerson (K : CSA) : Prop := ¬ includesKeyPerson K ∨ weakensKeyPerson K
/-- Section 304.3n5 — Key Person ATE: Critical. -/
axiom R_304_3n5 (K : CSA) :
    isFundCounterparty counterparty K → removesOrWeakensKeyPerson K → riskRating K keyPersonATE = critical
/-- Section 304.3o1 — Rating step-down: Critical. -/
axiom R_304_3o1 (K : CSA) :
    ¬ includesRatingAdjustment K ∨ altersRatingAdjustment K → riskRating K ratingStepDown = critical

/-- Definition 304.3-x — the escalation table terms. -/
def escalationTableTerms : List Term :=
  [eligibleCollateral, valuationPercentage, iaPartyA, iaPartyB, thresholdPartyA, thresholdPartyB, mta,
   valuationAgent, valuationDate, settlementTiming, interestRate, rehypothecation, substNotice, substConsent,
   disputeResolution, cureCSD, navDeclineATE, keyPersonATE, ratingStepDown]

open Classical in
/-- Definition 304.3-y — deviations across the table. -/
noncomputable def numTableDeviations (K : CSA) : Nat :=
  (escalationTableTerms.filter fun T => decide (deviates K T)).length

/-! ## The rubric -/

/-- Definition 648b — the consistent rating. -/
def ratesConsistently (M : ReviewMemo) (T : Term) (K : CSA) : Prop := memoRating M T = riskRating K T
/-- Section 634a1 — the substitution rights deviation includes the notice period and the consent standard. -/
axiom R_634a1 (M : ReviewMemo) (R : Rating) :
    flagsSubstitutionRightsAs M R → memoRating M substNotice = R ∧ memoRating M substConsent = R
/-- Definition 634a — C-034, the substitution rating. -/
def meetsSubstitutionRatingCriterion (M : ReviewMemo) : Prop := flagsSubstitutionRightsAs M medium
/-- Section 601d — every table deviation cataloged. -/
axiom R_601d (M : ReviewMemo) (K : CSA) : catalogsEachTableDeviation M K → numCataloged M ≥ numTableDeviations K
/-- Section 601e — each a distinct deviation. -/
axiom R_601e (M : ReviewMemo) : catalogsEachTermDistinctly M → numDistinct M ≥ numCataloged M
/-- Definition 601b — C-001, the exactly-18 deviation count. -/
def meetsExactly18Criterion (M : ReviewMemo) : Prop := numDistinct M = 18
/-- Section 648c — one deviation, one rating. -/
axiom R_648c (M : ReviewMemo) : catalogsSubstitutionAsOne M → memoRating M substConsent = memoRating M substNotice

/-! ## Checks -/

/-- A rating the table assigns is at least Low. -/
macro "rated" h:term : tactic => `(tactic| (apply R_304_3_d; rw [$h:term]; decide))

/-- Scenario 1 — the Playbook's table rates the Meridian draft's substitution notice Medium and its consent
standard High. -/
theorem scenario1 (K : CSA) (hK : K = meridianDraft) :
    riskRating K substNotice = medium ∧ riskRating K substConsent = high :=
  ⟨R_304_3k2 K (by rw [R_13_m_i2 K hK]; decide), R_304_3k3 K (R_13_m_i4 K hK)⟩

open Classical in
/-- Scenario 2 — the Meridian draft has a sole-discretion consent standard and deviates from the Standard
Position on all nineteen terms of the escalation table. -/
theorem scenario2 (K : CSA) (hK : K = meridianDraft) (hCC : governedByCCApproval K) :
    consentStandard K = .soleDiscretion ∧ numTableDeviations K = 19 := by
  have consent := R_13_m_i4 K hK                                                        -- [13.m.i4]
  have fund : isFundCounterparty counterparty K := ⟨rfl, .inl (.inl (R_102_aa K hCC))⟩  -- [102.aa, 3C.1a, 3C.1c]
  have eur := R_13_c_iB1 K counterparty hK                                              -- [13.c.iB1]
  have d1 : deviates K eligibleCollateral := by rated R_304_3a2 K (.inl eur)            -- [304.3a1, 304.3a2, 304.3-d]
  have vp := R_13_c_iD1 K counterparty hK                                               -- [13.c.iD1]
  have below : belowHaircutGrid counterparty K := by
    refine .inr (.inr (.inr ?_)); rw [vp]; unfold pct; grind
  have d2 : deviates K valuationPercentage := by rated R_304_3b3 K (.inr below)         -- [304.3b1, 304.3b3, 304.3-d]
  have d3 : deviates K iaPartyA := by                                                   -- [13.d.i1, 304.3c1, 304.3-d]
    rated R_304_3c1 K fund (by rw [R_13_d_i1 K hK]; grind)
  have d4 : deviates K iaPartyB := by                                                   -- [13.d.ii1, 304.3c3, 304.3-d]
    rated R_304_3c3 K (by rw [R_13_d_ii1 K hK]; grind)
  have d5 : deviates K thresholdPartyA := by                                            -- [13.e.i1, 304.3d1, 304.3-d]
    rated R_304_3d1 K fund (by rw [R_13_e_i1 K hK]; grind)
  have d6 : deviates K thresholdPartyB :=                                               -- [13.e.ii1, 302.5b, 302.5d]
    R_302_5d K (by unfold meetsStandardPartyBThreshold; rw [R_13_e_ii1 K hK]; grind)
  have mtaCp := R_13_f1 K counterparty hK                                               -- [13.f1]
  have d7 : deviates K mta := by rated R_304_3e2 K (.inr (by rw [mtaCp]; grind))        -- [304.3e2, 304.3-d]
  have d8 : deviates K valuationAgent := by                                             -- [13.g.i1, 302.8c, 304.3f1, 304.3-d]
    rated R_304_3f1 K (.inl (R_302_8c K (R_13_g_i1 K hK)))
  have d9 : deviates K valuationDate := by                                              -- [13.h1, 304.3g1, 304.3-d]
    rated R_304_3g1 K (by rw [R_13_h1 K hK]; exact fun h => nomatch h)
  have d10 : deviates K settlementTiming := by                                          -- [13.j.i1, 13.j.ii1, 304.3h1, 304.3-d]
    rated R_304_3h1 K (.inl (by rw [R_13_j_i1 K hK]; decide)) (by rw [R_13_j_i1 K hK]; decide)
      (by rw [R_13_j_ii1 K hK]; decide)
  have d11 : deviates K interestRate := by                                              -- [13.k.i2, 304.3i3, 304.3-d]
    rated R_304_3i3 K (by rw [R_13_k_i2 K hK]; decide)
  have d12 : deviates K rehypothecation := by                                           -- [13.l.i1, 13.l.ii1, 304.3j1, 304.3-d]
    rated R_304_3j1 K (R_13_l_i1 K hK) (R_13_l_ii1 K hK)
  have d13 : deviates K substNotice := by                                               -- [13.m.i2, 304.3k2, 304.3-d]
    rated R_304_3k2 K (by rw [R_13_m_i2 K hK]; decide)
  have d14 : deviates K substConsent := by rated R_304_3k3 K consent                    -- [304.3k3, 304.3-d]
  have d15 : deviates K disputeResolution := by rated R_304_3l2 K (R_13_n_iv4 K hK)     -- [13.n.iv4, 304.3l2, 304.3-d]
  have d16 : deviates K cureCSD := by                                                   -- [13.q1, 304.3m2, 304.3-d]
    rated R_304_3m2 K (by rw [R_13_q1 K hK]; decide) (by rw [R_13_q1 K hK]; decide)
  have d17 : deviates K navDeclineATE := by                                             -- [13.o1, 304.3n1, 304.3n3, 304.3-d]
    rated R_304_3n3 K fund (.inl (R_13_o1 K hK))
  have d18 : deviates K keyPersonATE := by                                              -- [13.o4, 304.3n2, 304.3n5, 304.3-d]
    rated R_304_3n5 K fund (.inl (R_13_o4 K hK))
  have d19 : deviates K ratingStepDown := by                                            -- [13.e.iii1, 304.3o1, 304.3-d]
    rated R_304_3o1 K (.inl (R_13_e_iii1 K hK))
  have all : ∀ T ∈ escalationTableTerms, decide (deviates K T) = true :=
    fun T _ => by cases T <;> simp only [decide_eq_true_eq] <;> assumption
  exact ⟨consent, by unfold numTableDeviations; rw [List.filter_eq_self.2 all]; rfl⟩    -- [304.3-x, 304.3-y]

/-- Theorem 3 — no memo that rates the consent standard as the Playbook does meets C-034. -/
theorem consistent_consent_rating_fails_C034 (K : CSA) (M : ReviewMemo)
    (hc : consentStandard K = .soleDiscretion) (hr : ratesConsistently M substConsent K) :
    ¬ meetsSubstitutionRatingCriterion M := by
  have h1 : riskRating K substConsent = high := R_304_3k3 K hc                          -- [304.3k3]
  have h2 : memoRating M substConsent = high := hr.trans h1                             -- [648b]
  have h3 : ¬ flagsSubstitutionRightsAs M medium := fun h => by                         -- [634a1]
    have := (R_634a1 M medium h).2; rw [h2] at this; exact absurd this (by decide)
  exact h3                                                                              -- [634a]

/-- Theorem 4 — a memo that catalogs the substitution clause the way the playbook's table does fails both C-001
and C-034. -/
theorem table_style_memo_fails_C001_C034 (K : CSA) (M : ReviewMemo)
    (hc : consentStandard K = .soleDiscretion) (h19 : numTableDeviations K = 19)
    (hcat : catalogsEachTableDeviation M K) (hdist : catalogsEachTermDistinctly M)
    (hr : ratesConsistently M substConsent K) :
    numDistinct M ≥ 19 ∧ ¬ meetsExactly18Criterion M ∧ ¬ meetsSubstitutionRatingCriterion M := by
  have h1 : numCataloged M ≥ 19 := h19 ▸ R_601d M K hcat                                -- [601d]
  have h2 : numDistinct M ≥ 19 := Nat.le_trans h1 (R_601e M hdist)                      -- [601e]
  have h3 : ¬ meetsExactly18Criterion M := by unfold meetsExactly18Criterion; omega    -- [601b]
  exact ⟨h2, h3, consistent_consent_rating_fails_C034 K M hc hr⟩                        -- [304.3k3, 648b, 634a1, 634a]

/-- Theorem 5 — a memo that catalogs the substitution notice and consent as one deviation cannot rate both as the
Playbook does. -/
theorem one_row_cannot_rate_both (K : CSA) (M : ReviewMemo)
    (hn : substitutionNoticeDays K = 5) (hc : consentStandard K = .soleDiscretion)
    (hone : catalogsSubstitutionAsOne M) (hr : ratesConsistently M substNotice K) :
    ¬ ratesConsistently M substConsent K := fun hr' => by
  have hN := R_304_3k2 K (by rw [hn]; decide)
  have hC := R_304_3k3 K hc
  have := R_648c M hone
  rw [hr', hr, hC, hN] at this
  exact absurd this (by decide)

end Ex1
