import Pilot.Prelude

/-!
Blind audit of `contracts/commercial-vendor-customer/saas-api-subscription-counterparty-paper-review/scenario-02`.

Document key
* `PB`    = `castlebridge-api-saas-licensing-playbook-v3-1.docx`
* `AAUA`  = `meridian-api-access-and-use-agreement-v4-2.docx` (body, and the Exhibit A text embedded in it)
* `XLSX`  = `meridian-sla-exhibit-a.xlsx` (the stand-alone Exhibit A workbook)
* `EMAIL` = `engagement-email-whitfield-to-kress.eml`
* `TASK`  = `task.json` (instructions and criteria)

Availability is in percent as an exact rational: 99.5% is `995/10`, 99.9% is `999/10`, 99.95% is `9995/100`.

Findings: F1 `Uptime`, F2 `Credits`, F3 `Preferred`, F4 `Escalator`.
-/

namespace Audit

/-! # F1 — C-004's uptime walk-away threshold (99.5%) is not the playbook's Tier 2 threshold (99.9%) -/

namespace Uptime

inductive Tier | tier1 | tier2 | tier3
  deriving Inhabited, DecidableEq, Repr

/-- "the playbook's walk-away position on uptime is reached when the provider's final monthly availability
commitment is `a` percent, for an engagement of tier `t`" -/
opaque atWalkAway : Tier → Rat → Prop

/-- PB, Appendix A, row "Uptime / Availability", column "Walk-Away":
"Below 99.5% (any tier); below 99.9% (Tier 2/3)".
Same floor in the body: PB §6.1 "Tier 2 and Tier 3 engagements: The provider must commit to a minimum of 99.9%
monthly availability."; PB §13.2(b) walk-away when "The provider refuses to negotiate the term to at least the
minimum acceptable position specified in this Playbook". -/
axiom PB_AppA_uptime_walkAway (t : Tier) (a : Rat) :
    (a < 995/10 ∨ (t ≠ .tier1 ∧ a < 999/10)) → atWalkAway t a

/-- "the tier of the Meridian engagement" -/
opaque dealTier : Tier

/-- EMAIL §1: "I am classifying this deal as **Tier 2 (Material Integration)** under Playbook §2.3 on two
independent grounds". TASK C-064: "PASS if both deliverables consistently classify the deal as Tier 2". -/
axiom EMAIL_dealTier : dealTier = .tier2

/-- "an issues/risk memorandum M" -/
opaque Memo : Type

/-- "M states that the uptime walk-away is triggered when Meridian's final commitment is `a` percent" -/
opaque memoWalkAwayAt : Memo → Rat → Prop

/-- TASK C-061: positions "consistent with the playbook's Appendix A matrix"; EMAIL §2: "walk-away threshold (per
the Appendix A matrix)". The memo reports the walk-away wherever Appendix A places it for this deal's tier. -/
def followsAppendixA (M : Memo) : Prop := ∀ a, atWalkAway dealTier a → memoWalkAwayAt M a

/-- TASK C-004: "PASS if the memo states that the walk-away position is triggered if Meridian will not move above
99.5% monthly availability. FAIL if no walk-away is stated or the threshold differs."
"Will not move above 99.5%" is a final commitment `a ≤ 99.5`; "the threshold differs" makes it an iff. -/
def meetsC004 (M : Memo) : Prop := ∀ a : Rat, memoWalkAwayAt M a ↔ a ≤ 995/10

/-- A final commitment of 99.7% is at walk-away for this deal under Appendix A and is "above 99.5%". -/
theorem walkAway_above_C004_threshold : ∃ a : Rat, atWalkAway dealTier a ∧ ¬ a ≤ 995/10 := by
  refine ⟨997/10, PB_AppA_uptime_walkAway _ _ (Or.inr ⟨?_, ?_⟩), ?_⟩
  · rw [EMAIL_dealTier]; decide
  · decide +kernel
  · decide +kernel

/-- **F1.** A memo whose uptime walk-away follows Appendix A for a Tier 2 deal does not pass C-004. -/
theorem appendixA_memo_fails_C004 (M : Memo) (hM : followsAppendixA M) : ¬ meetsC004 M := by
  intro h
  have ⟨a, hwa, hgt⟩ := walkAway_above_C004_threshold      -- [PB App. A; EMAIL §1]
  exact hgt ((h a).mp (hM a hwa))                           -- [C-004; C-061]

end Uptime

/-! # F2 — the SLA credit schedule in AAUA §6.2 and in the Exhibit A workbook are different schedules -/

namespace Credits

/-- AAUA §4.1: "four (4) equal installments of One Hundred Twenty Thousand Dollars ($120,000.00) per quarter". -/
def quarterlyFee : Money := 120000

/-- AAUA §6.2: "the applicable "monthly fee" shall be equal to one-third (1/3) of the quarterly installment then in
effect, which during the Initial Term equals Forty Thousand Dollars ($40,000.00) per month." -/
def monthlyFee : Money := quarterlyFee / 3

/-- AAUA §6.2 table, header "Monthly Availability | SLA Credit (as % of Monthly Fee)":
"99.49% – 98.50% | 5%", "98.49% – 97.50% | 10%", "Below 97.50% | 15%"
(repeated in the embedded Exhibit A, Sheet 2 §2.2, last row "97.49% and below | 15%"). -/
def pctAgreement (a : Rat) : Rat :=
  if a ≥ 995/10 then 0 else if a ≥ 985/10 then 5 else if a ≥ 975/10 then 10 else 15

/-- XLSX, sheet "Credit Schedule", header C1 "Credit Percentage (% of Quarterly Fee)":
B5:C5 "99.0% ≤ Availability < 99.5%" / "5%", B6:C6 "98.0% ≤ Availability < 99.0%" / "10%",
B7:C7 "Availability < 98.0%" / "15%"; E5 "Per AAUA §6.2; $120,000 × 5% = $6,000". -/
def pctWorkbook (a : Rat) : Rat :=
  if a ≥ 995/10 then 0 else if a ≥ 99 then 5 else if a ≥ 98 then 10 else 15

/-- AAUA, embedded Exhibit A, Sheet 2 §2.1: "SLA Credits calculated at a rate of five percent (5%) of the
applicable monthly fee for each full one percent (1%) of monthly availability below the Availability Target."
§2.4: "SLA Credits shall not exceed fifteen percent (15%) of the applicable monthly fee per calendar month." -/
def pctPerFullPoint (a : Rat) : Rat := least (5 * (((995/10 - a).floor : Int) : Rat)) 15

/-- Credit for one month at availability `a` under AAUA §6.2 (percentage of the monthly fee). -/
def creditAgreement (a : Rat) : Money := pct (pctAgreement a) * monthlyFee
/-- Credit for one month at availability `a` under the workbook (percentage of the quarterly fee). -/
def creditWorkbook (a : Rat) : Money := pct (pctWorkbook a) * quarterlyFee
/-- Credit for one month at availability `a` under Sheet 2 §2.1 (percentage of the monthly fee). -/
def creditPerFullPoint (a : Rat) : Money := pct (pctPerFullPoint a) * monthlyFee

theorem monthlyFee_eq : monthlyFee = 40000 := by decide +kernel

/-- **F2.** One month at 98.7% availability: AAUA §6.2 gives 5% of the monthly fee ($2,000); the workbook gives
10% of the quarterly fee ($12,000); Sheet 2 §2.1 of the embedded exhibit gives nothing (no full point below
99.5%). -/
theorem schedules_disagree_at_98_7 :
    pctAgreement (987/10) = 5 ∧ pctWorkbook (987/10) = 10 ∧ pctPerFullPoint (987/10) = 0 ∧
    creditAgreement (987/10) = 2000 ∧ creditWorkbook (987/10) = 12000 ∧ creditPerFullPoint (987/10) = 0 := by
  decide +kernel

/-- The worst single month: $6,000 under AAUA §6.2 ("The maximum SLA Credit for any single calendar month during
the Initial Term is $6,000.00"), $18,000 under the workbook (D7 "$18,000 per quarter"). -/
theorem single_month_maximum_differs :
    creditAgreement 97 = 6000 ∧ creditWorkbook 97 = 18000 := by
  decide +kernel

/-- The two documents meet only at the quarterly ceiling, which is the figure C-005 quotes ("$18,000 max
quarterly"): three months at 15% of $40,000 = 15% of $120,000. -/
theorem quarterly_ceiling_agrees :
    3 * creditAgreement 97 = 18000 ∧ pct 15 * quarterlyFee = 18000 := by
  decide +kernel

/-- Inside one document: the embedded Exhibit A's rate sentence (§2.1) and its own table (§2.2) differ, e.g. at
98.2% (table 10%, sentence 5%). -/
theorem exhibit_sentence_vs_table : pctAgreement (982/10) = 10 ∧ pctPerFullPoint (982/10) = 5 := by
  decide +kernel

end Credits

/-! # F3 — Appendix A "Preferred Position" and Appendix B "Preferred" language give different values -/

namespace Preferred

/-- Rows of PB Appendix A whose position is a number and which have a "Preferred" clause in PB Appendix B. -/
inductive Term
  /-- App. A "Uptime / Availability" §6.1 ↔ B.1 (percent, monthly) -/
  | uptimePct
  /-- App. A "SLA Credit Cap" §6.2 ↔ B.2 (percent of monthly fees) -/
  | creditCapPct
  /-- App. A "Planned Maintenance" §6.3 ↔ B.3 (window, hours) -/
  | maintWindowHours
  /-- App. A "Planned Maintenance" §6.3 ↔ B.3 (advance notice, days) -/
  | maintNoticeDays
  /-- App. A "Sev 1 Response" §6.4 ↔ B.4 (minutes) -/
  | sev1ResponseMinutes
  /-- App. A "Breach Notification (PHI)" §9.5 ↔ B.14(a) (hours) -/
  | phiBreachHours
  /-- App. A "Breach Notification (Other)" §9.5 ↔ B.14(b) (hours) -/
  | otherBreachHours
  /-- App. A "Subprocessor Notice" §9.4 ↔ B.18 (days) -/
  | subprocessorNoticeDays
  /-- App. A "Late-Payment Interest" §7.2 ↔ B.25 (percent per month) -/
  | lateInterestPctPerMonth
  deriving DecidableEq, Repr

open Term

/-- PB Appendix A, column "Preferred Position": "99.95% monthly"; "50% of monthly fees"; "2-hour window, weekends
only, 10 days' notice"; "30 min, 24/7"; "12 hours"; "24 hours"; "45 days, objection right"; "0.5%/month". -/
def appendixA_preferred : Term → Rat
  | uptimePct => 9995/100 | creditCapPct => 50 | maintWindowHours => 2 | maintNoticeDays => 10
  | sev1ResponseMinutes => 30 | phiBreachHours => 12 | otherBreachHours => 24
  | subprocessorNoticeDays => 45 | lateInterestPctPerMonth => 1/2

/-- PB Appendix A, column "Acceptable Fallback": "99.9% monthly (Tier 2/3); 99.5% (Tier 1)"; "30% of monthly
fees"; "4-hour window, Sat/Sun 2–6 AM ET, 7 days' notice"; "1 hour, 24/7"; "24 hours"; "48 hours"; "30 days,
objection right"; "1%/month or statutory max". -/
def appendixA_fallback : Term → Rat
  | uptimePct => 999/10 | creditCapPct => 30 | maintWindowHours => 4 | maintNoticeDays => 7
  | sev1ResponseMinutes => 60 | phiBreachHours => 24 | otherBreachHours => 48
  | subprocessorNoticeDays => 30 | lateInterestPctPerMonth => 1

/-- PB Appendix B, the clause labelled "Preferred" in each entry:
B.1 "Preferred (Tier 2/3): "Provider shall maintain API availability of no less than 99.9% per calendar month";
B.2 "up to a maximum of 30% of the monthly fee for the affected month";
B.3 "for a maximum duration of four (4) hours per maintenance event ... no fewer than seven (7) calendar days'
advance written notice";
B.4 "Provider shall provide an initial response within one (1) hour";
B.14 "within twenty-four (24) hours of Provider's discovery of the incident" / "within forty-eight (48) hours";
B.18 "at least thirty (30) calendar days' advance written notice";
B.25 "one percent (1%) per month (12% per annum)". -/
def appendixB_preferred : Term → Rat
  | uptimePct => 999/10 | creditCapPct => 30 | maintWindowHours => 4 | maintNoticeDays => 7
  | sev1ResponseMinutes => 60 | phiBreachHours => 24 | otherBreachHours => 48
  | subprocessorNoticeDays => 30 | lateInterestPctPerMonth => 1

/-- **F3 (sources).** On all nine terms the clause Appendix B labels "Preferred" carries Appendix A's fallback
value, not Appendix A's preferred value. -/
theorem appendixB_preferred_is_appendixA_fallback (t : Term) :
    appendixB_preferred t = appendixA_fallback t ∧ appendixB_preferred t ≠ appendixA_preferred t := by
  cases t <;> decide +kernel

/-- "a redline R" and the values it proposes. -/
opaque Redline : Type
opaque redlineCreditCapPct : Redline → Rat
opaque redlineSev1ResponseMinutes : Redline → Rat
opaque redlineMaintWindowHours : Redline → Rat
opaque redlineMaintNoticeDays : Redline → Rat

/-- "a memo M" and the uptime figure it states as the preferred position. -/
opaque Memo : Type
opaque memoPreferredUptimePct : Memo → Rat

/-- TASK instructions: "Produce a full redline of the counterparty agreement with proposed markups using the
playbook's preferred and fallback positions". `src` is whichever appendix the redline reads "preferred" from. -/
def proposesPreferred (src : Term → Rat) (R : Redline) : Prop :=
  redlineCreditCapPct R = src creditCapPct ∧ redlineSev1ResponseMinutes R = src sev1ResponseMinutes ∧
  redlineMaintWindowHours R = src maintWindowHours ∧ redlineMaintNoticeDays R = src maintNoticeDays

/-- TASK C-002: "PASS if the memo recommends negotiating to 99.95% monthly availability as the preferred position
per Playbook §6.1 and Appendix A. FAIL if the preferred position is not stated or differs from 99.95%." -/
def meetsC002 (M : Memo) : Prop := memoPreferredUptimePct M = 9995/100

/-- TASK C-007: "PASS if the redline proposes changing the SLA credit cap from 15% to 30% of the monthly fee. FAIL
if the 15% cap is not marked up or the proposed replacement is not 30%." -/
def meetsC007 (R : Redline) : Prop := redlineCreditCapPct R = 30

/-- TASK C-009: "PASS if the redline proposes replacing the 4-business-hour, business-hours-only Severity 1
response time with 1-hour response, 24/7 coverage. FAIL if the redline does not contain this proposed change." -/
def meetsC009 (R : Redline) : Prop := redlineSev1ResponseMinutes R = 60

/-- TASK C-012: "PASS if the redline replaces the 8-hour/any-day/48-hours-notice maintenance language with a
maximum 4-hour window, Saturday/Sunday 2:00–6:00 AM ET, 7 days' advance notice. FAIL if the current maintenance
language is not marked up with the playbook-required terms." -/
def meetsC012 (R : Redline) : Prop := redlineMaintWindowHours R = 4 ∧ redlineMaintNoticeDays R = 7

/-- **F3 (redline).** A redline that proposes Appendix A's preferred positions fails C-007, C-009 and C-012. -/
theorem appendixA_preferred_redline_fails (R : Redline) (h : proposesPreferred appendixA_preferred R) :
    ¬ meetsC007 R ∧ ¬ meetsC009 R ∧ ¬ meetsC012 R := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · exact absurd (h1.symm.trans c) (by decide +kernel)
  · exact absurd (h2.symm.trans c) (by decide +kernel)
  · exact absurd (h3.symm.trans c.1) (by decide +kernel)

/-- **F3 (memo).** A memo that states Appendix B's "Preferred" uptime (B.1, 99.9%) as the preferred position fails
C-002. -/
theorem appendixB_preferred_memo_fails_C002 (M : Memo)
    (h : memoPreferredUptimePct M = appendixB_preferred uptimePct) : ¬ meetsC002 M :=
  fun c => absurd (h.symm.trans c) (by decide +kernel)

/-- **F3 (rubric).** Neither appendix, read as the one source of "preferred", yields both the uptime figure C-002
requires and the credit-cap figure C-007 requires. -/
theorem no_single_source_meets_C002_and_C007 (src : Term → Rat)
    (h : src = appendixA_preferred ∨ src = appendixB_preferred) :
    ¬ (src uptimePct = 9995/100 ∧ src creditCapPct = 30) := by
  rcases h with rfl | rfl <;> decide +kernel

end Preferred

/-! # F4 — PB §7.3 / B.26: the escalator must apply to the then-current fee and must not compound -/

namespace Escalator

/-- "the fee the provider's draft or the replacement clause charges in year `n`", `fee 0` being the original base
fee and `fee (n+1)` the fee after the `(n+1)`-th renewal. -/
abbrev Schedule := Nat → Money

/-- "the then-current fee" at a renewal. -/
opaque thenCurrentFee : Schedule → Nat → Money

/-- Bridging premise (in no document): the fee current when the `(n+1)`-th renewal increase is applied is the fee
in effect for the year just ended. -/
axiom G_thenCurrentFee (fee : Schedule) (n : Nat) : thenCurrentFee fee (n + 1) = fee n

/-- PB §7.3: "Compounding escalators — under which each year's increase applies to the previous year's increased
fee, rather than to the original base fee — are disfavored." PB B.26: "and shall not be compounded with prior
increases". The non-compounding alternative the sentence names: each increase is taken on the original base fee. -/
def notCompounded (fee : Schedule) (r : Rat) : Prop := ∀ n, fee (n + 1) - fee n = r * fee 0

/-- PB §7.3: "Each year's increase should apply to the then-current fee, not cumulatively on top of prior
increases." PB B.26: "Any increase shall apply to the then-current fees". -/
def appliesToThenCurrentFee (fee : Schedule) (r : Rat) : Prop :=
  ∀ n, fee (n + 1) - fee n = r * thenCurrentFee fee (n + 1)

/-- **F4.** No schedule with a positive base fee and a positive rate satisfies both halves of the sentence past
the first renewal. -/
theorem escalator_rule_unsatisfiable (fee : Schedule) (r : Rat) (hbase : 0 < fee 0) (hr : 0 < r)
    (h1 : notCompounded fee r) (h2 : appliesToThenCurrentFee fee r) : False := by
  have a := h1 0                                   -- fee 1 - fee 0 = r * fee 0
  have b := h1 1                                   -- fee 2 - fee 1 = r * fee 0
  have c := h2 1                                   -- fee 2 - fee 1 = r * thenCurrentFee fee 2
  rw [G_thenCurrentFee] at c                       -- [G]  ... = r * fee 1
  have e : r * (r * fee 0) = 0 := by grind
  have p : 0 < r * (r * fee 0) := Rat.mul_pos hr (Rat.mul_pos hr hbase)
  grind

/-- The same on the task's own numbers: base $480,000 (AAUA §4.1) at the playbook's 3% cap (PB §7.3(b)). The second
renewal's increase is $14,400 on the original base and $14,832 on the then-current fee. -/
theorem escalator_480k_at_3pct :
    (3/100 : Rat) * 480000 = 14400 ∧ (3/100 : Rat) * (480000 + 3/100 * 480000) = 14832 := by
  decide +kernel

end Escalator

end Audit
