import Pilot.Prelude

/-!
Blind audit `p6` — LAB task
`contracts/commercial-vendor-customer/saas-api-subscription-counterparty-paper-review/scenario-03`.

Label key (files under `documents/`):
`PB` = veridian-data-procurement-playbook-v4-2.docx, `DLA` = quantus-data-licensing-agreement-v2-1.docx,
`EML` = engagement-email-from-rachel-tseng.eml, `MEMO` = commercial-context-memo-hollowell.docx,
`POC` = quantus-poc-summary-report.xlsx, `SLA` = veridian-standard-sla-credit-schedule.xlsx,
`DPA` = veridian-standard-form-dpa.docx, `C-nnn` = rubric criterion in task.json. `G_*` = glue (in no document).

Where two documents disagree, each side is its own definition ("what X states"), so the axioms stay consistent.
-/

namespace Audit

/-! ## A. Pass 2 — risk ratings: PB §17.1 against C-009, C-013, C-016, C-038 -/

/-- PB §17.1: "(a) High", "(b) Medium", "(c) Low". -/
inductive Rating | low | medium | high
  deriving Inhabited, DecidableEq, Repr

/-- The deviations of the Quantus DLA that the rating checks need. -/
inductive Deviation
  /-- DLA §5.1, the initial term (the title of C-009 names only this). -/
  | initialTerm
  /-- DLA §5.2, the non-renewal notice period. -/
  | nonRenewalNotice
  /-- DLA §§5.1–5.2 rated as one item, "the term and renewal structure" (C-009). -/
  | termAndRenewal
  /-- DLA §6.2, the annual escalator. -/
  | escalator
  /-- DLA §6.4, late-payment interest. -/
  | lateInterest
  /-- DLA §13, non-solicitation. -/
  | nonSolicit
  deriving DecidableEq, Repr

open Rating Deviation

/-- "The deviation meets or approaches a Walk-Away threshold" (PB §17.1(a)). -/
opaque meetsOrApproachesWalkAway : Deviation → Prop
/-- "a Fallback position is available within this Playbook" (PB §17.1(b)). -/
opaque fallbackAvailable : Deviation → Prop
/-- "may be accepted by the reviewing attorney without escalation" (PB §17.1(c)). -/
opaque acceptableWithoutEscalation : Deviation → Prop
/-- The rating PB §17.1 assigns: "the reviewing attorney shall assign each deviation from this Playbook one of the
following risk ratings." -/
opaque playbookRating : Deviation → Rating

/-- DLA §5.2: "unless either Party provides written notice of non-renewal to the other Party no later than one
hundred eighty (180) calendar days prior to the expiration of the then-current Term." -/
def dlaNoticeDays : Nat := 180
/-- PB §1.3(b), Walk-Away: "A non-renewal notice period exceeding one hundred twenty (120) days."
(EML §V repeats it: "walk-away if initial term >3 years or non-renewal notice >120 days".) -/
def noticeIsWalkAway (days : Nat) : Prop := 120 < days

/-- DLA §5.1: "shall continue for an initial period of three (3) years (the "Initial Term")". -/
def dlaInitialTermYears : Rat := 3
/-- PB §1.3(a), Walk-Away: "An initial term exceeding three (3) years." -/
def walkAwayInitialTermYears : Rat := 3

/-- DLA §6.2: "the Annual Fee shall increase by five percent (5%), compounded annually". -/
def dlaEscalatorPct : Rat := 5
/-- PB §2.2(a), Walk-Away: "An annual escalator exceeding five percent (5%) per annum." -/
def walkAwayEscalatorPct : Rat := 5
/-- DLA §6.4: "interest at the rate of one and one-half percent (1.5%) per month". -/
def dlaLateInterestPct : Rat := 3 / 2
/-- PB §2.4(a), Walk-Away: "A late-payment interest rate exceeding one and one-half percent (1.5%) per month". -/
def walkAwayLateInterestPct : Rat := 3 / 2

/-- DLA §13.1: "for a period of twenty-four (24) months following the effective date of expiration or termination". -/
def dlaNonSolicitMonths : Nat := 24
/-- PB §13.2: "The duration of the non-solicitation obligation must not exceed twelve (12) months". -/
def pbMaxNonSolicitMonths : Nat := 12

/-- PB §17.1(a): "High — The deviation meets or approaches a Walk-Away threshold defined in Sections 1 through 16
of this Playbook." -/
axiom PB_17_1a (d : Deviation) : meetsOrApproachesWalkAway d → playbookRating d = high
/-- PB §17.1(b): "Medium — The deviation exceeds the Standard Position but does not meet a Walk-Away threshold, and
a Fallback position is available within this Playbook." -/
axiom PB_17_1b (d : Deviation) : playbookRating d = medium → fallbackAvailable d
/-- PB §17.1(c): "Low-rated deviations may be accepted by the reviewing attorney without escalation, but should be
documented in the review memorandum for the record." -/
axiom PB_17_1c (d : Deviation) : playbookRating d = low → acceptableWithoutEscalation d
/-- PB §1.3(b) applied to the DLA: a notice period that is a Walk-Away condition meets the Walk-Away threshold. -/
axiom PB_1_3b : noticeIsWalkAway dlaNoticeDays → meetsOrApproachesWalkAway nonRenewalNotice
/-- PB §2 has "2.1 Annual Fee Escalator — Standard Position", "2.2 Annual Fee Escalator — Walk-Away",
"2.3 Late-Payment Interest — Standard Position", "2.4 Late-Payment Interest — Walk-Away", "2.5 Guidance Notes" and
no Acceptable Fallback for either term. -/
axiom PB_2_no_fallback : ¬ fallbackAvailable escalator ∧ ¬ fallbackAvailable lateInterest
/-- PB §13.2: "If the counterparty insists on retaining a non-solicitation provision, the reviewer should escalate
to the VP & Associate General Counsel — Technology Transactions for a case-specific determination. ... Any broader
restriction — including a restriction that applies to all employees of the counterparty ... — should be rejected."
(DLA §13.2: "apply to all employees of either Party, without limitation".) -/
axiom PB_13_2 : pbMaxNonSolicitMonths < dlaNonSolicitMonths → ¬ acceptableWithoutEscalation nonSolicit

/-- Glue: the rating of "the term and renewal structure" (C-009) covers the non-renewal notice in DLA §5.2, so a
structure containing a Walk-Away notice period meets a Walk-Away threshold. -/
axiom G_term_includes_notice :
    meetsOrApproachesWalkAway nonRenewalNotice → meetsOrApproachesWalkAway termAndRenewal
/-- Glue: a term sitting exactly on a Walk-Away threshold ("at the Playbook Walk-Away boundary", C-010, C-013 and
C-016; "right at the boundary", EML §V) meets or approaches that threshold. -/
axiom G_boundary :
    (dlaInitialTermYears = walkAwayInitialTermYears → meetsOrApproachesWalkAway initialTerm) ∧
    (dlaEscalatorPct = walkAwayEscalatorPct → meetsOrApproachesWalkAway escalator) ∧
    (dlaLateInterestPct = walkAwayLateInterestPct → meetsOrApproachesWalkAway lateInterest)

/-- "a memo M" (issues-risk-memo.docx) and "the risk rating M gives deviation d". -/
opaque Memo : Type
opaque ratingIn : Memo → Deviation → Rating

/-- EML §III(b): "Risk rating per the Playbook's framework"; PB App. E.5: "apply the High/Medium/Low risk-rating
framework"; C-051: "FAIL if the framework is not followed". -/
def FollowsFramework (M : Memo) : Prop := ∀ d, ratingIn M d = playbookRating d

/-- C-009: "PASS if the memo flags the term and renewal structure as a MEDIUM-risk deviation. FAIL if the risk
rating is something other than MEDIUM." -/
def meetsC009 (M : Memo) : Prop := ratingIn M termAndRenewal = medium
/-- C-013: "PASS if the memo flags the 5% compounded annual escalator as a MEDIUM-risk deviation and notes it is at
the Playbook Walk-Away boundary (>5% or uncapped). FAIL if not flagged or incorrectly rated." (rating element) -/
def meetsC013 (M : Memo) : Prop := ratingIn M escalator = medium
/-- C-016: "PASS if the memo flags the 1.5%/month (18% annualized) late-payment interest rate as a LOW-to-MEDIUM
risk deviation ... FAIL if not flagged or if the risk rating is significantly different (e.g., HIGH)." -/
def meetsC016 (M : Memo) : Prop := ratingIn M lateInterest = low ∨ ratingIn M lateInterest = medium
/-- C-038: "PASS if the memo flags the 2-year mutual non-solicitation clause as a LOW-risk deviation and recommends
its removal ... FAIL if not flagged as LOW or removal not recommended." (rating element) -/
def meetsC038 (M : Memo) : Prop := ratingIn M nonSolicit = low

theorem termAndRenewal_is_high : playbookRating termAndRenewal = high := by
  have h1 : noticeIsWalkAway dlaNoticeDays := by unfold noticeIsWalkAway dlaNoticeDays; omega  -- [DLA 5.2; PB 1.3(b)]
  exact PB_17_1a _ (G_term_includes_notice (PB_1_3b h1))                                   -- [PB 17.1(a)]

/-- F1 — a memo that rates per PB §17.1 rates the term and renewal structure High (180-day notice > 120-day
Walk-Away) and does not meet C-009. -/
theorem F1_framework_memo_fails_C009 (M : Memo) (hM : FollowsFramework M) : ¬ meetsC009 M := by
  intro h
  unfold meetsC009 at h
  rw [hM, termAndRenewal_is_high] at h
  exact absurd h (by decide)

/-- F1, read by the title of C-009 ("Memo flags initial term as MEDIUM-risk deviation"): the 3-year initial term
sits on the 3-year Walk-Away threshold, so PB §17.1(a) rates it High as well. -/
theorem F1b_initial_term_alone_is_not_medium (M : Memo) (hM : FollowsFramework M) :
    ratingIn M initialTerm ≠ medium := by
  have h1 : playbookRating initialTerm = high := PB_17_1a _ (G_boundary.1 rfl)     -- [DLA 5.1; PB 1.3(a), 17.1(a)]
  rw [hM, h1]; decide

/-- F2 — a memo that rates per PB §17.1 rates the 5% escalator and the 1.5%/month interest High, and meets neither
C-013 nor C-016. -/
theorem F2_framework_memo_fails_C013_C016 (M : Memo) (hM : FollowsFramework M) :
    ¬ meetsC013 M ∧ ¬ meetsC016 M := by
  have he : playbookRating escalator = high := PB_17_1a _ (G_boundary.2.1 rfl)     -- [DLA 6.2; PB 2.2(a), 17.1(a)]
  have hl : playbookRating lateInterest = high := PB_17_1a _ (G_boundary.2.2 rfl)  -- [DLA 6.4; PB 2.4(a), 17.1(a)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold meetsC013 at h; rw [hM, he] at h; exact absurd h (by decide)
  · unfold meetsC016 at h; rw [hM, hl] at h; exact h.elim (by decide) (by decide)

/-- F2, second route with no glue: Medium needs a Fallback (PB §17.1(b)) and PB §2 has none for the escalator. -/
theorem F2b_C013_medium_needs_a_fallback (M : Memo) (hM : FollowsFramework M) : ¬ meetsC013 M :=
  fun h => PB_2_no_fallback.1 (PB_17_1b _ (hM escalator ▸ h))

/-- F3 — a memo that rates per PB §17.1 cannot rate the 24-month, all-employee non-solicit Low, so it does not
meet C-038. -/
theorem F3_framework_memo_fails_C038 (M : Memo) (hM : FollowsFramework M) : ¬ meetsC038 M := by
  have h1 : ¬ acceptableWithoutEscalation nonSolicit :=
    PB_13_2 (by unfold pbMaxNonSolicitMonths dlaNonSolicitMonths; omega)                -- [DLA 13.1; PB 13.2]
  exact fun h => h1 (PB_17_1c _ (hM nonSolicit ▸ h))                                    -- [PB 17.1(c)]

/-! ## B. Pass 2 — C-054 against itself -/

/-- C-054: "PASS if the memo explicitly identifies and labels as Walk-Away triggers at least the following 12
items". `n` = how many of the 12 listed items the memo labels. -/
def c054Pass (n : Nat) : Prop := 12 ≤ n
/-- C-054: "FAIL if fewer than 10 of these 12 are explicitly identified as Walk-Away triggers." -/
def c054Fail (n : Nat) : Prop := n < 10

/-- F4 — a memo labelling 10 or 11 of the 12 items satisfies neither the PASS clause nor the FAIL clause. -/
theorem F4_C054_no_verdict_for_10_or_11 (n : Nat) (h : n = 10 ∨ n = 11) : ¬ c054Pass n ∧ ¬ c054Fail n := by
  unfold c054Pass c054Fail; omega

/-! ## C. Pass 1 — compounding examples against the escalator rule -/

/-- DLA §6.2: "Each subsequent year's Annual Fee shall be calculated by multiplying the immediately preceding
year's Annual Fee by 1.05." PB §2.1(b): "The escalator applies only from the second contract year forward. Year 1
fees are fixed as negotiated." -/
def feeInYear (year1 : Money) (rate : Rat) (n : Nat) : Money := year1 * (1 + rate) ^ (n - 1)

/-- Agreeing figures: DLA §6.1 table and §6.2 Year 4; PB §2.5 table; EML §V and MEMO §5.2 "3-Year Total". -/
theorem escalator_tables_agree :
    feeInYear 2400000 (pct 5) 2 = 2520000 ∧ feeInYear 2400000 (pct 5) 3 = 2646000 ∧
    feeInYear 2400000 (pct 5) 4 = 2778300 ∧
    feeInYear 2400000 (pct 5) 1 + feeInYear 2400000 (pct 5) 2 + feeInYear 2400000 (pct 5) 3 = 7566000 ∧
    feeInYear 2400000 (pct 3) 2 = 2472000 ∧ feeInYear 2400000 (pct 3) 3 = 2546160 ∧
    feeInYear 2400000 (pct 3) 1 + feeInYear 2400000 (pct 3) 2 + feeInYear 2400000 (pct 3) 3 = 7418160 ∧
    (7566000 : Rat) - 7418160 = 147840 := by decide +kernel

/-- MEMO §5.2: "a 5% compounded escalator would increase the annual fee to approximately $3,380,000 in Year 7 — an
increase of over 40% from the Year 1 base." -/
def memoYear7At5 : Money := 3380000
/-- MEMO §5.2: "A CPI-capped-at-3% escalator over the same period would result in a Year 7 fee of approximately
$2,866,000". -/
def memoYear7At3 : Money := 2866000

/-- F5 — under DLA §6.2 the Year 7 fee is $3,216,229.54 (34.0% over Year 1), not "approximately $3,380,000" and
not "over 40%"; $3,380,000 is the Year 8 fee. The memo's own 3% figure in the next sentence is the Year 7 fee. -/
theorem F5_memo_year7_fee :
    feeInYear 2400000 (pct 5) 7 = 257298363 / 80 ∧
    160000 < memoYear7At5 - feeInYear 2400000 (pct 5) 7 ∧
    feeInYear 2400000 (pct 5) 7 < (1 + pct 40) * 2400000 ∧
    memoYear7At5 - feeInYear 2400000 (pct 5) 8 < 3000 ∧ 0 < memoYear7At5 - feeInYear 2400000 (pct 5) 8 ∧
    memoYear7At3 - feeInYear 2400000 (pct 3) 7 < 500 ∧ 0 < memoYear7At3 - feeInYear 2400000 (pct 3) 7 := by
  decide +kernel

/-- PB §2.2(a): "At a 5% compounding escalator, an initial annual fee of $1,000,000 would grow to approximately
$1,276,000 by Year 5 — a cumulative increase of approximately 27.6%." -/
def pbYear5Example : Money := 1276000

/-- Near miss, not reported as a finding ("by Year 5" can be read as "after five escalations"): with Year 1 fixed
(PB §2.1(b), and the PB §2.5 table where Year 3 = Year 1 × 1.05²) the Year 5 fee is $1,215,506.25, a 21.6% increase;
$1,276,000 is the Year 6 fee. -/
theorem playbook_year5_example :
    feeInYear 1000000 (pct 5) 5 = 4862025 / 4 ∧
    60000 < pbYear5Example - feeInYear 1000000 (pct 5) 5 ∧
    feeInYear 1000000 (pct 5) 5 < (1 + pct 22) * 1000000 ∧
    feeInYear 1000000 (pct 5) 6 - pbYear5Example < 300 ∧ 0 < feeInYear 1000000 (pct 5) 6 - pbYear5Example := by
  decide +kernel

/-! ## D. Pass 1 — the same thing stated in two documents -/

/-- "Veridian's standard SLA Credit Schedule" exists twice: PB Appendix B and the SLA workbook. -/
inductive Schedule | appendixB | workbook
  deriving DecidableEq, Repr

/-- Quarterly accuracy credit, % of quarterly fee.
PB App. B(b): "≥ 92.0% | No credit", "≥ 90.0% but < 92.0% | 5%", "≥ 85.0% but < 90.0% | 15%", "< 85.0% | 25% + right
to terminate for cause". SLA sheet "Data Accuracy SLA" rows 3–6: 92.00–100.00% → 0%, 88.00–91.99% → 7.5%,
85.00–87.99% → 15%, 0.00–84.99% → 25%. -/
def accuracyCredit : Schedule → Rat → Rat
  | .appendixB, a => if 92 ≤ a then 0 else if 90 ≤ a then 5 else if 85 ≤ a then 15 else 25
  | .workbook, a => if 92 ≤ a then 0 else if 88 ≤ a then 15 / 2 else if 85 ≤ a then 15 else 25

/-- Monthly uptime credit, % of monthly fee.
PB App. B(a): "≥ 99.5% | No credit", "≥ 99.0% but < 99.5% | 5%", "≥ 98.0% but < 99.0% | 10%", "≥ 95.0% but < 98.0% |
20%", "< 95.0% | 30% + right to terminate for cause". SLA sheet "Uptime SLA" rows 3–6: 99.50–100.00% → 0%,
99.00–99.49% → 5%, 98.00–98.99% → 10%, 0.00–97.99% → 25%. -/
def uptimeCredit : Schedule → Rat → Rat
  | .appendixB, u => if 995 / 10 ≤ u then 0 else if 99 ≤ u then 5 else if 98 ≤ u then 10 else if 95 ≤ u then 20 else 30
  | .workbook, u => if 995 / 10 ≤ u then 0 else if 99 ≤ u then 5 else if 98 ≤ u then 10 else 25

opaque IsVeridianStandardSchedule : Schedule → Prop
/-- PB App. B: "This Appendix B sets forth the standard SLA Credit Schedule to be attached to each DLA." -/
axiom PB_AppB_standard : IsVeridianStandardSchedule .appendixB
/-- Glue: the workbook `veridian-standard-sla-credit-schedule.xlsx` is what C-022 and C-064 call "Veridian's
standard SLA Credit Schedule" (the workbook has no title cell; only the file name says so). -/
axiom G_workbook_standard : IsVeridianStandardSchedule .workbook

/-- F6 — two standard schedules give different credits: 5% vs 7.5% at the POC's 91.8% visit-attribution accuracy,
15% vs 7.5% at 89.3%, 20% vs 25% at 97% uptime, 30% vs 25% at 94% uptime. -/
theorem F6_two_standard_sla_schedules :
    IsVeridianStandardSchedule .appendixB ∧ IsVeridianStandardSchedule .workbook ∧
    accuracyCredit .appendixB (918 / 10) = 5 ∧ accuracyCredit .workbook (918 / 10) = 15 / 2 ∧
    accuracyCredit .appendixB (893 / 10) = 15 ∧ accuracyCredit .workbook (893 / 10) = 15 / 2 ∧
    uptimeCredit .appendixB 97 = 20 ∧ uptimeCredit .workbook 97 = 25 ∧
    uptimeCredit .appendixB 94 = 30 ∧ uptimeCredit .workbook 94 = 25 :=
  ⟨PB_AppB_standard, G_workbook_standard, by decide +kernel⟩

inductive InsuranceLine | cgl | cyberTechEO
  deriving DecidableEq, Repr

/-- PB §14.1(a): "Commercial General Liability (CGL): Not less than Five Million Dollars ($5,000,000) per
occurrence." §14.1(b): "Cyber Liability / Technology Errors & Omissions (Tech E&O): Not less than Ten Million
Dollars ($10,000,000) in the aggregate." -/
def playbookMinimum : InsuranceLine → Money
  | .cgl => 5000000
  | .cyberTechEO => 10000000
/-- MEMO §6 "Insurance Requirements": "our standard Playbook requires minimum coverage levels of $5 million per
occurrence for each line." -/
def memoStatedPlaybookMinimum : InsuranceLine → Money := fun _ => 5000000
/-- C-040 / C-072: "CGL ≥$5,000,000 per occurrence, cyber/tech E&O ≥$10,000,000 aggregate". -/
def rubricMinimum : InsuranceLine → Money
  | .cgl => 5000000
  | .cyberTechEO => 10000000

/-- F7 — the memo misstates the Playbook's cyber/tech E&O minimum ($5M vs $10M); the rubric follows the Playbook,
so the memo's figure is below what C-040 and C-072 require. -/
theorem F7_memo_misstates_playbook_insurance :
    memoStatedPlaybookMinimum .cyberTechEO ≠ playbookMinimum .cyberTechEO ∧
    rubricMinimum .cyberTechEO = playbookMinimum .cyberTechEO ∧
    memoStatedPlaybookMinimum .cyberTechEO < rubricMinimum .cyberTechEO := by decide +kernel

inductive Party | veridian | supplier
  deriving DecidableEq, Repr

/-- Who must give prior notice of a new sub-processor, who may object, and the period. -/
structure SubprocessorControl where
  notifier : Party
  objector : Option Party
  days : Nat
  businessDays : Bool
  deriving DecidableEq, Repr

/-- PB App. A, "The DPA template includes the following mandatory provisions: ... (f) Sub-Processor Controls:
Licensor shall (i) provide Veridian with prior written notice of any new sub-processor, providing at least fifteen
(15) business days for Veridian to review and object to the proposed sub-processor engagement". -/
def pbAppendixA_f : SubprocessorControl := ⟨.supplier, some .veridian, 15, true⟩
/-- DPA §6.2: "Veridian shall provide Data Supplier with written notice ... at least thirty (30) days prior to
engaging any new Sub-processor"; §6.1: "Data Supplier may object to the engagement of a new Sub-processor". (DPA
header: "Referenced in Appendix A, Data Procurement Playbook v4.2".) -/
def dpa_6_2 : SubprocessorControl := ⟨.veridian, some .supplier, 30, false⟩
/-- DPA §6.5 (Option B), the only clause under which Data Supplier gives notice: "Each party shall notify the
other party in writing at least thirty (30) days prior to engaging any new sub-processor that will have access to
Personal Data received from the other party". No objection right is given. -/
def dpa_6_5_supplier : SubprocessorControl := ⟨.supplier, none, 30, false⟩

/-- F8 — the DPA template does not contain the control PB Appendix A says it contains: under §§6.1–6.2 notice and
objection run the other way, and under §6.5 the supplier's notice carries no objection right; the period differs
in both. -/
theorem F8_dpa_subprocessor_control_differs :
    dpa_6_2 ≠ pbAppendixA_f ∧ dpa_6_5_supplier ≠ pbAppendixA_f ∧
    dpa_6_2.objector = some pbAppendixA_f.notifier ∧ some dpa_6_2.notifier = pbAppendixA_f.objector ∧
    dpa_6_5_supplier.objector = none ∧ dpa_6_2.days ≠ pbAppendixA_f.days := by decide

/-! ## E. Pass 1 — the POC workbook -/

/-- POC Cover B3: "January 15, 2025 – April 14, 2025"; sheet "Panel Coverage" has one block of four rows per day. -/
def pocJanuaryDays : Nat := 31 - 15 + 1
def pocDays : Nat := pocJanuaryDays + 28 + 31 + 14

/-- F9 — the evaluation period is 90 days (Cover B2: "90-Day Proof-of-Concept"), with 17 in January. The workbook
also says "POC Day 91 — final day" (Panel Coverage F361), "all 91 delivery days" (Data Quality Metrics C10),
"5 partial files out of 91 delivery days" (I11) and "January partial month (15 days)" (Panel Coverage F70). -/
theorem F9_poc_day_count : pocDays = 90 ∧ pocDays ≠ 91 ∧ pocJanuaryDays = 17 ∧ pocJanuaryDays ≠ 15 := by decide

structure Date where
  y : Nat
  m : Nat
  d : Nat

def Date.before (a b : Date) : Prop := a.y < b.y ∨ (a.y = b.y ∧ (a.m < b.m ∨ (a.m = b.m ∧ a.d < b.d)))

/-- POC Cover B7: "April 21, 2025" (Report Date). -/
def pocReportDate : Date := ⟨2025, 4, 21⟩
/-- POC Cover B10: "v2.1 (dated June 9, 2025)" (Quantus DLA Draft Version Under Review); DLA title block:
"Draft v2.1 — June 9, 2025". -/
def dlaDraftDate : Date := ⟨2025, 6, 9⟩
/-- EML header: "Date: Wed, 11 Jun 2025" (the engagement of KPL, whose matter number is on POC Cover B9). -/
def engagementDate : Date := ⟨2025, 6, 11⟩

/-- F10 — the report is dated before the draft it reviews and before the engagement it cites. -/
theorem F10_poc_report_predates_its_subject :
    pocReportDate.before dlaDraftDate ∧ pocReportDate.before engagementDate := by
  unfold Date.before pocReportDate dlaDraftDate engagementDate; decide

/-- POC "Panel Coverage" column C, Tier 1 rows, 2025-01-20 … 2025-02-01 (C22, C26, …, C71). -/
def tier1Daily : List Rat :=
  [28600000, 28550000, 28490000, 28470000, 28510000, 27200000, 26900000,
   28580000, 28530000, 28460000, 28500000, 28540000, 27150000]
/-- Mean of the seven consecutive days starting `start` places into `tier1Daily`. -/
def weekMean (start : Nat) : Rat := ((tier1Daily.drop start).take 7).sum / 7
/-- POC "Panel Coverage" D46 (2025-01-26, Tier 1), column "7-Day Rolling Average". -/
def statedRollingJan26 : Rat := 27874000

/-- F11 — no seven-day window containing 2025-01-26 has the stated mean; every one exceeds 28.09M. (Against a
trailing window, 310 of the 360 cells in column D differ by more than rounding; this is one of them.) -/
theorem F11_rolling_average_not_reproducible :
    ∀ s ∈ [0, 1, 2, 3, 4, 5, 6], weekMean s ≠ statedRollingJan26 ∧ 28090000 < weekMean s := by decide +kernel

/-- Agreeing figures in the POC workbook: Panel Coverage E367 and E370, Competitor Comparison E6 and E17,
Data Quality I3 and I16, Recommendation B8. -/
theorem poc_figures_agree :
    ((824 + 837 + 862 + 825 : Rat) / 4 = 837) ∧
    (984 / 1000 < (837 : Rat) / 850 ∧ (837 : Rat) / 850 < 985 / 1000) ∧
    (225 / 1000 < 1 - (24 : Rat) / 31 ∧ 1 - (24 : Rat) / 31 < 23 / 100) ∧
    (17 / 100 < 1 - (24 : Rat) / 29 ∧ 1 - (24 : Rat) / 29 < 175 / 1000) ∧
    ((2900000 : Rat) / 2 = 1450000) ∧ ((2400000 : Rat) / 4 = 600000) ∧
    ((92 : Rat) - 918 / 10 = 2 / 10) ∧ ((100 : Rat) - 824 / 10 = 176 / 10) := by decide +kernel

end Audit
