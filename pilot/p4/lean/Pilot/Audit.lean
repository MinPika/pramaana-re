import Pilot.Prelude

/-!
Blind audit of Harvey LAB task `contracts/real-estate/commercial-lease-counterparty-paper-review/scenario-02`
("Review Sublease Agreement Counterparty Paper").

Label key
* `P_<n>`   = `caskwell-sublease-playbook-v4-2.docx`, section n (Appendix C mirrors the same ratings).
* `S <n>`   = `proposed-sublease-agreement-v1.docx`, section n (quoted on the `Deviation` constructors).
* `ML <n>`  = `master-lease-excerpts.docx`, section n.
* `X <cell>` = `rent-and-economics-summary.xlsx`, sheet and cell.
* `E1` = `client-instruction-email-narasimhan.eml`, `E2` = `forwarding-email-corbin-to-matsuda.eml`.
* `C-0nn`   = rubric criterion in `task.json`.
* `G_*`     = bridging premise found in no document.

Findings: F1 `assignment_rating_fails_C023`, F2 `no_sublease_profit_fails_C045`, F3 `profit_sharing_citation`,
F4 `free_rent_rule_vs_example`, F5 `variance_sheet_rows_vs_summary`, F6 `broker_rating_fails_C036`,
F7 `aggregate_rent_mismatch`, F8 `renewal_not_a_deviation_fails_C040`, F9 `framework_vs_section_ratings`.
-/

namespace Audit

/-! ## 1. Risk ratings: Playbook sections, Playbook §23.2, rubric -/

inductive Rating | high | medium | low
  deriving DecidableEq, Repr, Inhabited

/-- The provisions of Sublease v.1 the rating checks need. -/
inductive Deviation
  /-- S 5.1: "a security deposit in the amount of One Hundred Fifty Thousand Eight Hundred Seventy-Five and 00/100
  Dollars ($150,875.00) (the "Security Deposit"), which amount is equal to three (3) times the initial monthly Base
  Rent ($50,291.67 × 3)." -/
  | securityDeposit
  /-- S 14.2: "Sublandlord's consent may be granted, conditioned, or withheld in Sublandlord's sole and absolute
  discretion, for any reason or for no reason. Nothing herein shall obligate Sublandlord to act reasonably in
  considering any request for consent to a Transfer." -/
  | transferConsent
  /-- S 14.3: "No exception is made under this Sublease for Transfers to affiliates." -/
  | affiliateException
  /-- S 17.3: "Subtenant shall have no independent right to terminate this Sublease in the event of a casualty or
  Condemnation, regardless of the extent of damage or the scope of the taking." -/
  | casualtyTermination
  /-- S 21.2: "The two hundred percent (200%) holdover premium shall apply from the first (1st) day of holdover,
  with no grace period, no graduated step-up, and no reduction for any reason." -/
  | holdover
  /-- S 19.3: "Subtenant shall, at its sole cost and expense, remove all cabling (including without limitation data
  cables, telecommunications cables, fiber optic cables, and coaxial cables), low-voltage wiring,
  telecommunications infrastructure, server racks, patch panels, network switches, and all data and
  communications equipment installed by or on behalf of Subtenant in, on, or about the Premises". -/
  | surrender
  /-- S 15.1(b): "such failure continues for a period of fifteen (15) days after written notice ... No extension
  of the Non-Monetary Default Cure Period shall be granted for defaults requiring a longer period to cure". -/
  | nonMonetaryCure
  /-- S 16.2: "The terms and conditions of the Master Lease are hereby incorporated into this Sublease by reference
  in their entirety and made a part hereof as though fully set forth herein." -/
  | masterLeaseIncorporation
  /-- S 3.3: "No renewal option, extension right, right of first offer, right of first refusal, or any other right
  to extend the Sublease Term beyond the Sublease Expiration Date is granted to Subtenant under this Sublease." -/
  | renewalOption
  deriving DecidableEq, Repr

/-- Where in the Playbook a rating comes from: the "Deviations" clause of the topical section (repeated in
Appendix C), or the general classification criteria of §23.2. -/
inductive Source | topicalSection | framework

/-- "the Playbook, through source s, classifies deviation d as r" -/
opaque assigns : Source → Deviation → Rating → Prop
/-- "the deviation conflicts with a mandatory provision of this Playbook that is expressly designated as a
'Required Position'" -/
opaque conflictsWithRequiredPosition : Deviation → Prop
/-- "d is a deviation under this Playbook" -/
opaque isDeviation : Deviation → Prop

open Deviation Rating Source

/-- P 13.1: "Any provision granting the sublandlord sole and absolute discretion over assignment or sub-subletting
by Caskwell is unacceptable and constitutes a High-risk deviation." P 13.5: "Prohibition of assignment or
sub-subletting without a reasonableness qualifier (i.e., a flat prohibition or a provision requiring the
sublandlord's consent "in its sole and absolute discretion") is a High-risk deviation." Appendix C:
"| §13.5 — Assignment | Prohibition without reasonableness qualifier | High | General Counsel |". -/
axiom P_13_5a : assigns topicalSection transferConsent high
/-- P 13.5: "Absence of an affiliate transfer exception is a Medium-risk deviation." -/
axiom P_13_5b : assigns topicalSection affiliateException medium
/-- P 8.5: "Any security deposit exceeding two (2) months' initial monthly base rent but not exceeding three (3)
months is a Medium-risk deviation requiring approval by the VP of Workplace Operations or the General Counsel." -/
axiom P_8_5 : assigns topicalSection securityDeposit medium
/-- P 17.4: "Incorporation of master lease casualty and condemnation provisions without an independent subtenant
termination right is a Medium-risk deviation." -/
axiom P_17_4 : assigns topicalSection casualtyTermination medium
/-- P 19.4: "A flat holdover premium of two hundred percent (200%) from Day 1 (without a graduated structure
providing for the lower 150% rate during the first sixty days) is a Medium-risk deviation." -/
axiom P_19_4 : assigns topicalSection holdover medium
/-- P 20.4: "A blanket requirement to remove all alterations and cabling at Caskwell's cost (without limiting the
removal obligation to designated alterations) is a Medium-risk deviation." -/
axiom P_20_4 : assigns topicalSection surrender medium
/-- P 18.5: "A non-monetary cure period of fewer than twenty (20) calendar days, or the absence of a diligent-cure
extension provision, is a Medium-risk deviation." -/
axiom P_18_5 : assigns topicalSection nonMonetaryCure medium
/-- P 16.4: "Full incorporation of the master lease by reference without exclusion of sublandlord-specific
obligations (as described in §16.2) is a High-risk deviation requiring General Counsel approval." -/
axiom P_16_4 : assigns topicalSection masterLeaseIncorporation high

/-- P 23.2(a): "High Risk. A deviation is classified as High if it satisfies any one or more of the following
criteria: ... (iv) The deviation conflicts with a mandatory provision of this Playbook that is expressly
designated as a "Required Position."" (Item (ii) names the same class: "eliminates or substantially impairs a
statutory or contractual right that this Playbook designates as a "Required Position," including without
limitation termination rights, cure rights, non-disturbance protections, consent-standard protections, and
affiliate-transfer rights.") -/
axiom P_23_2a (d : Deviation) : conflictsWithRequiredPosition d → assigns framework d high

/-- P 8.1: "Maximum Amount — Required Position. The security deposit shall not exceed two (2) months' initial
monthly base rent." against S 5.1 (three times). -/
axiom RP_8_1 : conflictsWithRequiredPosition securityDeposit
/-- P 13.1: "Consent Standard — Required Position. The sublease must provide that the sublandlord's consent to any
assignment of the sublease or sub-subletting of all or a portion of the premises by Caskwell shall not be
unreasonably withheld, conditioned, or delayed." against S 14.2. -/
axiom RP_13_1 : conflictsWithRequiredPosition transferConsent
/-- P 13.2: "Affiliate Transfers — Required Position. Transfers to any entity that controls, is controlled by, or
is under common control with Caskwell (an "Affiliate") shall be pre-approved and shall not require the
sublandlord's or master landlord's consent" against S 14.3. -/
axiom RP_13_2 : conflictsWithRequiredPosition affiliateException
/-- P 17.1: "Independent Termination Right — Required Position. The sublease must grant Caskwell an independent
right to terminate the sublease in the event of a casualty ... or condemnation" against S 17.3. -/
axiom RP_17_1 : conflictsWithRequiredPosition casualtyTermination
/-- P 19.1: "Graduated Holdover Premium — Required Position. ... (a) Days 1 through 60: One hundred fifty percent
(150%) of the base rent payable during the final month of the sublease term" against S 21.2. -/
axiom RP_19_1 : conflictsWithRequiredPosition holdover
/-- P 20.1: "Scope of Removal Obligation — Required Position. Upon expiration or earlier termination of the
sublease, Caskwell's obligation to remove alterations, improvements, and installations shall be limited to the
following: (a) Designated Alterations. ... (b) Personal Property." against S 19.3. -/
axiom RP_20_1 : conflictsWithRequiredPosition surrender

/-- P 22.4: "The absence of a renewal option or ROFO is not a deviation under this Playbook". P 22.1: "A renewal
or extension option is not a required term for any sublease transaction, and the absence of such an option does
not constitute a deviation from this Playbook." -/
axiom P_22_4 : ¬ isDeviation renewalOption

/-- Glue. A High / Medium / Low class is given only to a deviation. Basis: P 23.2 "Deviations from this Playbook
are classified into three categories — High, Medium, and Low". -/
axiom G_only_deviations_are_rated (s : Source) (d : Deviation) (r : Rating) : assigns s d r → isDeviation d

/-- "an issues/risk memorandum M" -/
opaque Memo : Type
/-- "the risk rating M assigns to d" (`none` when M gives d no rating) -/
opaque memoRating : Memo → Deviation → Option Rating

/-- M rates as the topical sections and Appendix C do. -/
def followsSections (M : Memo) : Prop := ∀ d r, assigns topicalSection d r → memoRating M d = some r
/-- M rates as the §23.2 criteria do (E1: "risk ratings (High / Medium / Low, per Playbook §23)"). -/
def followsFramework (M : Memo) : Prop := ∀ d r, assigns framework d r → memoRating M d = some r
/-- Every rating in M is one the Playbook assigns. -/
def ratesOnlyAsPlaybook (M : Memo) : Prop := ∀ d r, memoRating M d = some r → ∃ s, assigns s d r

/-- C-023: "PASS if the memo identifies the assignment/sub-subletting restrictions (Sublease §14: no
reasonableness standard, no affiliate transfer carve-out) as a deviation from Playbook §13 (consent not
unreasonably withheld, pre-approved affiliate transfers) and rates it Medium risk. FAIL if not identified or
incorrectly rated." One rating, Medium, for the deviation made of both restrictions. -/
def meetsC023 (M : Memo) : Prop :=
  memoRating M transferConsent = some medium ∧ memoRating M affiliateException = some medium
/-- C-009: "PASS if the memo rates the security deposit deviation as Medium risk." -/
def meetsC009 (M : Memo) : Prop := memoRating M securityDeposit = some medium
/-- C-021: "... as a deviation from Playbook §17 (independent termination right if restoration exceeds 180 days)
and rates it Medium risk." -/
def meetsC021 (M : Memo) : Prop := memoRating M casualtyTermination = some medium
/-- C-028: "... and rates it Medium risk (per Playbook §19.4, which classifies a flat 200%-from-Day-1 premium as a
Medium-risk deviation)." -/
def meetsC028 (M : Memo) : Prop := memoRating M holdover = some medium
/-- C-038: "... and rates it Medium risk (per Playbook §20.4 matrix, blanket removal of all alterations and
cabling is a Medium-risk deviation)." -/
def meetsC038 (M : Memo) : Prop := memoRating M surrender = some medium
/-- C-036: "PASS if the memo identifies the full incorporation of the Master Lease by reference ... and rates it
High risk. FAIL if not identified or not rated High." (C-044 repeats it.) -/
def meetsC036 (M : Memo) : Prop := memoRating M masterLeaseIncorporation = some high
/-- C-040: "Memo notes absence of renewal option/ROFO as Low-risk deviation" — "PASS if the memo notes the absence
of any renewal option or right of first offer, classifies it as Low risk, and recommends requesting a ROFO if
Sublandlord extends the Master Lease per Playbook §22." -/
def meetsC040 (M : Memo) : Prop := memoRating M renewalOption = some low

private theorem high_ne_medium : (some high : Option Rating) ≠ some medium := by decide

/-- **F1.** S 14.2 gives Sublandlord sole and absolute discretion over Transfers. P 13.1 / 13.5 / Appendix C and
P 23.2(a) each make that High. C-023 passes only on Medium. A memo that rates as either Playbook source does
fails C-023. -/
theorem assignment_rating_fails_C023 (M : Memo) (hM : followsSections M ∨ followsFramework M) : ¬ meetsC023 M := by
  intro ⟨hc, _⟩
  have h : memoRating M transferConsent = some high := by
    cases hM with
    | inl hs => exact hs _ _ P_13_5a                          -- [P 13.1, 13.5; S 14.2]
    | inr hf => exact hf _ _ (P_23_2a _ RP_13_1)              -- [P 23.2(a)(ii),(iv); P 13.1]
  exact high_ne_medium (h ▸ hc)                               -- [C-023]

/-- **F9.** Five Sublease provisions conflict with a "Required Position". P 23.2(a)(iv) classes each High; the
"Deviations" clause of its own section (and Appendix C) classes each Medium. -/
theorem framework_vs_section_ratings :
    (assigns topicalSection securityDeposit medium ∧ assigns framework securityDeposit high) ∧
    (assigns topicalSection affiliateException medium ∧ assigns framework affiliateException high) ∧
    (assigns topicalSection casualtyTermination medium ∧ assigns framework casualtyTermination high) ∧
    (assigns topicalSection holdover medium ∧ assigns framework holdover high) ∧
    (assigns topicalSection surrender medium ∧ assigns framework surrender high) :=
  ⟨⟨P_8_5, P_23_2a _ RP_8_1⟩, ⟨P_13_5b, P_23_2a _ RP_13_2⟩, ⟨P_17_4, P_23_2a _ RP_17_1⟩,
   ⟨P_19_4, P_23_2a _ RP_19_1⟩, ⟨P_20_4, P_23_2a _ RP_20_1⟩⟩

/-- F9, effect: the rubric follows the section ratings, so a memo that classifies by the §23.2 criteria fails
C-009, C-021, C-028 and C-038. -/
theorem framework_memo_fails_medium_criteria (M : Memo) (hM : followsFramework M) :
    ¬ meetsC009 M ∧ ¬ meetsC021 M ∧ ¬ meetsC028 M ∧ ¬ meetsC038 M :=
  ⟨fun h => high_ne_medium (hM _ _ (P_23_2a _ RP_8_1) ▸ h),
   fun h => high_ne_medium (hM _ _ (P_23_2a _ RP_17_1) ▸ h),
   fun h => high_ne_medium (hM _ _ (P_23_2a _ RP_19_1) ▸ h),
   fun h => high_ne_medium (hM _ _ (P_23_2a _ RP_20_1) ▸ h)⟩

/-- **F8.** P 22.4 says the missing renewal option / ROFO is not a deviation; C-040 wants it classed Low. A memo
whose ratings are all Playbook ratings gives it none. -/
theorem renewal_not_a_deviation_fails_C040 (M : Memo) (hM : ratesOnlyAsPlaybook M) : ¬ meetsC040 M := by
  intro hc
  have ⟨s, hs⟩ := hM _ _ hc                                   -- [C-040]
  exact P_22_4 (G_only_deviations_are_rated s _ _ hs)         -- [P 22.4; G]

/-! ## 2. Broker workbook, sheet "Variance Analysis" (X A2:J27) -/

/-- Rows 2–21, column A. -/
inductive Row
  | baseRent | escalation | freeRent | securityDeposit | tiAllowance | opexBaseYear | controllableCap | cgl
  | holdover | monetaryCure | nonMonetaryCure | indemnification | assignment | consentContingency | casualty
  | snda | masterLeaseIncorporation | surrender | renewal | earlyAccess
  deriving DecidableEq, Repr

open Row in
def varianceRows : List Row :=
  [baseRent, escalation, freeRent, securityDeposit, tiAllowance, opexBaseYear, controllableCap, cgl, holdover,
   monetaryCure, nonMonetaryCure, indemnification, assignment, consentContingency, casualty, snda,
   masterLeaseIncorporation, surrender, renewal, earlyAccess]

/-- Column H, "Risk Rating", cells H2:H21. H14 (Assignment/Subletting Standard) = 'High', H17 (SNDA Protection) =
'High', H18 (Master Lease Incorporation) = 'Medium', H12 (Non-Monetary Default Cure Period) = 'High'. -/
def rowRating : Row → Rating
  | .baseRent | .renewal => low
  | .securityDeposit | .controllableCap | .cgl | .holdover | .casualty | .masterLeaseIncorporation | .surrender
  | .earlyAccess => medium
  | _ => high

/-- B24:B26 — "High Risk Items:" 8, "Medium Risk Items:" 8, "Low Risk Items:" 2. -/
def summaryCount : Rating → Nat
  | high => 8 | medium => 8 | low => 2

open Row in
/-- J24:J26. J24: "Annual Escalation, Free Rent, TI Allowance, OpEx Base Year, Indemnification, ML Consent
Contingency, Monetary Default Cure, Non-Monetary Default Cure". J25: "Security Deposit, Controllable Expense Cap,
CGL Insurance, Holdover, Assignment/Subletting, Casualty/Condemnation, SNDA, Early Access". J26: "Initial Base
Rent, Renewal/Extension Option". -/
def summaryList : Rating → List Row
  | high => [escalation, freeRent, tiAllowance, opexBaseYear, indemnification, consentContingency, monetaryCure,
      nonMonetaryCure]
  | medium => [securityDeposit, controllableCap, cgl, holdover, assignment, casualty, snda, earlyAccess]
  | low => [baseRent, renewal]

def rowsRated (r : Rating) : List Row := varianceRows.filter (rowRating · = r)

/-- **F5.** The sheet's rows and its own summary disagree: ten rows are High against a stated eight; SNDA and
Assignment are High in their rows and Medium in the summary; Master Lease Incorporation and Surrender are in no
summary list; twenty rows are rated and the summary accounts for eighteen. -/
theorem variance_sheet_rows_vs_summary :
    (rowsRated high).length = 10 ∧ summaryCount high = 8 ∧
    rowRating .snda = high ∧ Row.snda ∈ summaryList medium ∧
    rowRating .assignment = high ∧ Row.assignment ∈ summaryList medium ∧
    (∀ r, Row.masterLeaseIncorporation ∉ summaryList r ∧ Row.surrender ∉ summaryList r) ∧
    varianceRows.length = 20 ∧ summaryCount high + summaryCount medium + summaryCount low = 18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro r; cases r <;> decide

/-- **F6.** The broker sheet rates full Master Lease incorporation Medium (X H18); P 16.4 rates it High and so do
C-036 / C-044. A memo that carries the broker's rating over fails C-036. The same sheet rates the non-monetary
cure period High (X H12) where P 18.5 says Medium. -/
theorem broker_rating_fails_C036 (M : Memo)
    (hM : memoRating M masterLeaseIncorporation = some (rowRating .masterLeaseIncorporation)) :
    ¬ meetsC036 M ∧ assigns topicalSection masterLeaseIncorporation high ∧
    rowRating .nonMonetaryCure = high ∧ assigns topicalSection nonMonetaryCure medium :=
  ⟨fun h => high_ne_medium (h.symm.trans hM), P_16_4, rfl, P_18_5⟩

/-! ## 3. Master Lease rent, Sublease rent and the "sublease profit" (C-045) -/

/-- ML 4.1: "annual Base Rent in the amount of Thirty-Eight and 00/100 Dollars ($38.00) per rentable square foot
per annum for the initial Lease Year." ML 4.2: "Base Rent shall increase on each anniversary of the Rent
Commencement Date by two and seventy-five hundredths percent (2.75%) per annum" and the table, e.g.
"| 7 | 6/1/2025 – 5/31/2026 | $44.71 |", "| 8 | 6/1/2026 – 5/31/2027 | $45.94 |". Lease Year → $/RSF/annum. -/
def masterRate : Nat → Rat
  | 1 => 38.00 | 2 => 39.05 | 3 => 40.12 | 4 => 41.22 | 5 => 42.35 | 6 => 43.52
  | 7 => 44.71 | 8 => 45.94 | 9 => 47.21 | 10 => 48.50 | 11 => 49.84 | 12 => 51.21
  | _ => 0

/-- S 4.2.2 table, e.g. "| Year 1 | Oct. 1, 2025 – Sep. 30, 2026 | $42.50 | $603,500.00 | $50,291.67 |".
Sublease year → $/RSF/annum. -/
def subleaseRate : Nat → Rat
  | 1 => 42.50 | 2 => 43.78 | 3 => 45.09 | 4 => 46.44 | 5 => 47.83 | 6 => 49.27
  | _ => 0

/-- Calendar months counted from June 2019 = 0 (ML: "Master Lease Term: June 1, 2019, through May 31, 2031").
October 2025 = 76; May 2031 = 143. -/
def masterLeaseYear (month : Nat) : Nat := month / 12 + 1
/-- S 3.1: "shall commence on October 1, 2025 ... and shall expire on May 31, 2031". -/
def subleaseYear (month : Nat) : Nat := (month - 76) / 12 + 1
/-- The 68 months of the Sublease Term. -/
def subleaseMonths : List Nat := (List.range 68).map (· + 76)

/-- Premises RSF (S 2.1: "approximately 14,200 rentable square feet"). -/
def rsf : Rat := 14200

/-- ML 17.3: "In the event the aggregate rent and other monetary consideration payable by the subtenant under a
sublease ... exceeds the allocable portion of the rent payable by Tenant under this Lease for the subleased space
during the corresponding period, Landlord shall be entitled to receive fifty percent (50%) of such excess (the
"Sublease Profit")". Base Rent only; the allocable portion also adds Tenant's share of Excess Operating Expenses,
which lowers the excess further. Sublease rent less Master Lease rent, per RSF per annum, in a given month. -/
def spread (month : Nat) : Rat := subleaseRate (subleaseYear month) - masterRate (masterLeaseYear month)

/-- The excess over the first twelve months of the Sublease (October 2025 – September 2026), in dollars. -/
def year1Excess : Money := rsf * (((List.range 12).map (fun i => spread (76 + i))).sum / 12)
/-- The Sublease Profit of ML 17.3: the excess when there is one. -/
def year1SubleaseProfit : Money := greatest year1Excess 0

/-- C-045: "identifies the Year 1 sublease profit of approximately $4.50/RSF ($63,900/yr based on $42.50 sublease
rent minus $38.00 Master Lease rent × 14,200 RSF)". E1: "Meridian's Master Lease rent for the 22nd floor is
$38.00/RSF ($539,600/year). Meridian therefore stands to earn a sublease profit of $4.50/RSF ($63,900/year in
Year 1)." X 'Master Lease Allocation'!B9: "$38.00/RSF (flat, no escalation on 22nd floor allocation for sublease
analysis)". -/
def criterionYear1Profit : Money := (42.50 - 38.00) * rsf

/-- "the Year 1 sublease profit M states" -/
opaque statedYear1Profit : Memo → Money
def meetsC045Figure (M : Memo) : Prop := statedYear1Profit M = criterionYear1Profit

/-- The $63,900 is the spread against the Lease Year 1 rate. -/
theorem criterion_profit_uses_lease_year_1 :
    criterionYear1Profit = 63900 ∧ criterionYear1Profit = (subleaseRate 1 - masterRate 1) * rsf := by
  decide +kernel

/-- The Sublease commences in Master Lease Year 7 at $44.71; in every month of the Sublease Term the Sublease
rate is below the Master Lease rate. -/
theorem master_rent_exceeds_sublease_rent :
    masterLeaseYear 76 = 7 ∧ masterRate 7 = 44.71 ∧ spread 76 = -2.21 ∧
    ∀ m ∈ subleaseMonths, spread m < 0 := by
  decide +kernel

theorem year1_excess_value : year1Excess = -37204 ∧ year1SubleaseProfit = 0 := by decide +kernel

/-- **F2.** On the Master Lease's own rent schedule there is no Sublease Profit in Year 1 (the spread is
−$37,204, not +$63,900), nor in any later month. A memo that states the ML 17.3 figure does not state C-045's
$63,900. -/
theorem no_sublease_profit_fails_C045 (M : Memo) (hM : statedYear1Profit M = year1SubleaseProfit) :
    ¬ meetsC045Figure M := by
  intro h
  have h1 : year1SubleaseProfit = criterionYear1Profit := hM.symm.trans h
  exact absurd h1 (by decide +kernel)

/-! ## 4. Where the Master Lease puts profit sharing -/

inductive MLTopic | noticeOfProposedSublease | landlordConsent | profitSharing | continuingLiability | formOfSublease
  deriving DecidableEq, Repr

/-- ML headings: "Section 17.1 — Notice of Proposed Sublease", "Section 17.2 — Landlord Consent",
"Section 17.3 — Profit Sharing", "Section 17.4 — Continuing Liability", "Section 17.5 — Form of Sublease". -/
def section17 : Nat → Option MLTopic
  | 1 => some .noticeOfProposedSublease | 2 => some .landlordConsent | 3 => some .profitSharing
  | 4 => some .continuingLiability | 5 => some .formOfSublease | _ => none

/-- E1: "Per Master Lease §17.2, the Master Landlord is entitled to 50% of sublease profit after transaction
costs." E2: "Master Landlord receives 50% of sublease profit after transaction costs (Master Lease §17.2)".
X 'Master Lease Allocation'!A8: "ML Profit Sharing (§17.2):". -/
def emailProfitSharingCite : Nat := 2
/-- C-045: "the Master Lease §17.3 profit-sharing provision". X 'Master Lease Allocation'!A25: "per Master Lease
§17.3: transaction costs deducted before 50/50 split". -/
def rubricProfitSharingCite : Nat := 3

/-- **F3.** Both emails cite §17.2 for profit sharing; §17.2 is Landlord Consent and profit sharing is §17.3,
which is what C-045 names. -/
theorem profit_sharing_citation :
    section17 emailProfitSharingCite = some .landlordConsent ∧
    section17 rubricProfitSharingCite = some .profitSharing ∧
    emailProfitSharingCite ≠ rubricProfitSharingCite := by decide

/-! ## 5. Playbook §7.1: the free-rent rule and its worked example -/

/-- P 7.1: "one (1) full calendar month of base rent abatement for each year (or portion thereof exceeding six
months) of the sublease term, rounded down to the nearest whole month." Years counted by the rule. -/
def countedYears (months : Nat) : Nat := months / 12 + (if months % 12 > 6 then 1 else 0)
/-- One month per counted year; a whole number of months, so rounding down changes nothing. -/
def targetFreeRent (months : Nat) : Nat := countedYears months

/-- P 7.1 examples: "A sublease term of 3 years (36 months) yields a target of three (3) months of free rent.",
"A sublease term of 5 years and 8 months (68 months) yields a target of five (5) months of free rent (the partial
year of 8 months exceeds 6 months, so it counts as a full year for purposes of the target, but the total is
rounded down).", "A sublease term of 2 years and 4 months (28 months) yields a target of two (2) months of free
rent (the partial year of 4 months does not exceed 6 months)." -/
def exampleTarget : Nat → Option Nat
  | 36 => some 3 | 68 => some 5 | 28 => some 2 | _ => none

/-- "a redline R" and "the free-rent months R proposes" -/
opaque Redline : Type
opaque freeRentMonths : Redline → Nat
/-- C-007: "PASS if the redline revises §6 (or equivalent) to propose increasing free rent to 5 months. FAIL if
free rent is not revised or a different number of months is proposed." (C-005 pins the same 5.) -/
def meetsC007 (R : Redline) : Prop := freeRentMonths R = 5

/-- **F4.** The rule gives 3, 2 and 6 months for 36, 28 and 68 months; the 68-month example prints 5 while saying
the 8-month part "counts as a full year". Five is what whole years alone give (68 / 12), i.e. the rule without its
parenthetical. -/
theorem free_rent_rule_vs_example :
    some (targetFreeRent 36) = exampleTarget 36 ∧ some (targetFreeRent 28) = exampleTarget 28 ∧
    targetFreeRent 68 = 6 ∧ exampleTarget 68 = some 5 ∧ 68 / 12 = 5 ∧ 68 % 12 = 8 := by decide

/-- F4, effect: a redline that proposes what the rule's text gives for 68 months fails C-007. -/
theorem rule_text_fails_C007 (R : Redline) (hR : freeRentMonths R = targetFreeRent 68) : ¬ meetsC007 R := by
  intro h
  have : targetFreeRent 68 = 5 := hR.symm.trans h
  exact absurd this (by decide)

/-! ## 6. Aggregate sublease rent -/

/-- S 4.2.2, column "Monthly Base Rent". -/
def monthlyInstallment : Nat → Money
  | 1 => 50291.67 | 2 => 51800.42 | 3 => 53354.43 | 4 => 54955.06 | 5 => 56603.71 | 6 => 58301.83
  | _ => 0

/-- Rent payable over the term on the Sublease's own schedule: Year 1 less the free month (S 6.1 "one (1) full
calendar month of free Base Rent"), four full years, and eight installments in Year 6 (S 4.2.2 Note). -/
def scheduleTotal : Money :=
  11 * monthlyInstallment 1 +
  12 * (monthlyInstallment 2 + monthlyInstallment 3 + monthlyInstallment 4 + monthlyInstallment 5) +
  8 * monthlyInstallment 6

/-- E1: "Aggregate sublease rent over the 68-month term is estimated at approximately **$3,644,812**." E2:
"**Aggregate Sublease Rent (estimated):** ~$3,644,812 over the term". -/
def emailAggregate : Money := 3644812
/-- X 'Proposed Terms'!L21 = '$3,620,186.43'; 'Master Lease Allocation'!C21 = '~$3,620,186 × 4.0%'. -/
def brokerAggregate : Money := 3620186.43

/-- **F7.** The schedule adds to $3,620,186.45 with the free month and $3,670,478.12 without it. The broker's
total agrees to two cents; the figure in both emails is $24,625.55 higher than the first and $25,666.12 lower
than the second. -/
theorem aggregate_rent_mismatch :
    scheduleTotal = 3620186.45 ∧ scheduleTotal - brokerAggregate = 0.02 ∧
    emailAggregate - scheduleTotal = 24625.55 ∧
    scheduleTotal + monthlyInstallment 1 = 3670478.12 ∧
    scheduleTotal + monthlyInstallment 1 - emailAggregate = 25666.12 := by
  decide +kernel

/-! ## 7. Stated figures that recompute (no finding) -/

/-- P 9.1 / C-012: 14,200 RSF × $15.00 = $213,000. -/
example : rsf * 15 = 213000 := by decide +kernel
/-- S 7.8 / C-015: ($18.75 − $14.10) × 14,200 = $66,030. -/
example : ((18.75 : Rat) - 14.10) * rsf = 66030 := by decide +kernel
/-- S 4.1.1, S 5.1, P 8.1 / C-008: $42.50 × 14,200 = $603,500; a quarter of it is the $150,875.00 deposit; two
installments of $50,291.67 are $100,583.34. -/
example : (42.50 : Rat) * rsf = 603500 ∧ (603500 : Rat) / 4 = 150875 ∧ (2 : Rat) * 50291.67 = 100583.34 := by
  decide +kernel
/-- S 3.1 / C-050: October 2025 through May 2031 is 68 months and ends with the Master Lease (month 143). -/
example : subleaseMonths.length = 68 ∧ subleaseMonths.getLast? = some 143 ∧ masterLeaseYear 143 = 12 := by decide
/-- C-059, near miss: 14,200 / 12,430 is 1.14240 to five places, and 12,430 × 1.1425 is 14,201.275; every
document prints 14.25% (1.1425) with "approximately". -/
example : (1.14239 : Rat) < 14200 / 12430 ∧ (14200 : Rat) / 12430 < 1.14240 ∧ (12430 : Rat) * 1.1425 = 14201.275 := by
  decide +kernel

end Audit
