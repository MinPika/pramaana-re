import Pilot.Prelude

/-!
Blind audit of LAB task `contracts/pe-funds/general-partner-management-company-agreement-counterparty-paper-review`.

Label key (files under the task's `documents/`; text dumps in `pilot/p3/sources/`):
`PB` = thelan-pers-gpmca-playbook.docx, `DR` = draft-gp-management-company-agreement.docx (the draft under review),
`LPA` = fund-iv-limited-partnership-agreement.docx, `PPM` = fund-iv-private-placement-memorandum.docx,
`SOT` = fund-iv-summary-of-terms.docx, `ADV` = ridgeway-management-form-adv-part-2a.docx,
`DDQ` = fund-iv-due-diligence-questionnaire-response.xlsx, `EML` = transmittal-of-draft-agreement.eml,
`C0nn` = rubric criterion in task.json. Axioms `D_*` are document facts, `R_*` are rules quoted from the playbook,
`G_*` are bridging premises found in no document.

Findings: F1 (C031), F2 (C002), F3 (playbook XVI), F4 (waterfall basis), F5 (organizational expense cap).
`Extra` holds cross-reference slips and recomputations that are checked here but not reported as findings.
-/

namespace Audit

/-- The eight files in `documents/`. -/
inductive Doc
  | playbook | draft | lpa | ppm | summaryOfTerms | formADV | ddq | transmittal
  deriving DecidableEq, Repr

open Doc

/-! ## F1 — C031 pins a $175 million commitment that no document states -/

namespace F1

/-- task.json, `instructions`: "Review a draft agreement against a negotiation playbook, LPA excerpts, ILPA principles
summary, fee/economics comparison spreadsheet, engagement instructions, an organizational chart, a PPM summary, and a
prior review memo (as a format precedent)." -/
inductive Input
  | draftAgreement | playbook | lpaExcerpts | ilpaPrinciplesSummary | feeEconomicsComparison
  | engagementInstructions | organizationalChart | ppmSummary | priorReviewMemo
  deriving DecidableEq, Repr

/-- What each file is, from its title page or subject line. The LPA and PPM are full documents; the PPM's Appendix C is
a text organizational chart. The Summary of Terms and Form ADV are the manager's own offering documents, the workbook is
the manager's DDQ response ("Due Diligence Questionnaire Response", 14 question-and-answer tabs), and the email "serves
as a transmittal cover only and does not contain substantive commentary or markup". -/
def supplies : Doc → List Input
  | .playbook => [.playbook]
  | .draft => [.draftAgreement]
  | .lpa => [.lpaExcerpts]
  | .ppm => [.ppmSummary, .organizationalChart]
  | .summaryOfTerms | .formADV | .ddq | .transmittal => []

/-- Four inputs the instructions list are supplied by no file. -/
theorem listed_inputs_not_supplied (d : Doc) :
    Input.engagementInstructions ∉ supplies d ∧ Input.ilpaPrinciplesSummary ∉ supplies d ∧
    Input.feeEconomicsComparison ∉ supplies d ∧ Input.priorReviewMemo ∉ supplies d := by
  cases d <;> decide

/-- "the dollar amount `d` states for Thelan PERS's commitment to Fund IV"; `none` when it states no amount. -/
opaque commitmentStated : Doc → Option Money

/-- Document fact (absence, by exhaustive search of all eight files including headers, footers and all 14 workbook
tabs): the string "175" occurs in none of them, and none states an amount for Thelan PERS's Fund IV commitment. The only
passages on commitment size are PB VI.B "Thelan PERS's commitment size — typically in the range of $100 million to
$250 million for core buyout fund commitments", PB XXXVI.D "Thelan PERS's anticipated commitment size in core buyout
funds typically exceeds $100 million", and EML "a potential commitment to Fund IV". -/
axiom D_commitment_unstated (d : Doc) : commitmentStated d = none

/-- "an issues/risk memo M" -/
opaque Memo : Type
/-- "M notes the relevance of the missing MFN provision to a contemplated Thelan PERS commitment of amount a" -/
opaque notesCommitment : Memo → Money → Prop
/-- "M passes C031" -/
opaque passesC031 : Memo → Prop

/-- C031, PASS clause: "PASS if the issues/risk memo notes the relevance of the missing MFN provision to Thelan PERS's
contemplated $175 million commitment to Fund IV, which exceeds the playbook's $100 million MFN threshold." -/
def passClauseC031 (M : Memo) : Prop := notesCommitment M 175000000

/-- Glue. C031's FAIL clause is looser than its PASS clause ("FAIL if the memo does not connect the MFN issue to the
client's commitment size or its exceeding the threshold"); a memo that meets neither clause is taken not to pass. -/
axiom G_C031_pass_clause (M : Memo) : passesC031 M → passClauseC031 M

/-- "a memo that follows the documents": every commitment amount it notes is stated in some document. -/
def followsDocuments (M : Memo) : Prop := ∀ a, notesCommitment M a → ∃ d, commitmentStated d = some a

/-- F1 — a memo whose commitment figures all come from the documents does not pass C031. -/
theorem F1_document_grounded_memo_fails_C031 (M : Memo) (hM : followsDocuments M) : ¬ passesC031 M := by
  intro h
  obtain ⟨d, hd⟩ := hM _ (G_C031_pass_clause M h)                                -- [C031 PASS clause]
  rw [D_commitment_unstated d] at hd                                              -- [no document states an amount]
  cases hd

end F1

/-! ## F2 — C002: the draft nets permanent write-downs; the PPM, Summary of Terms and DDQ describe a cost-basis fee base -/

namespace F2

/-- An unrealized Fund investment: capital applied to it, and the part of that cost permanently written down. -/
structure Holding where
  cost : Money
  permanentWriteDown : Money

/-- "0 < write-down < cost": written down, not written off. -/
def partlyWrittenDown (h : Holding) : Prop := 0 < h.permanentWriteDown ∧ h.permanentWriteDown < h.cost

/-- DR §1.1 "Invested Capital": capital contributions applied to Fund investments that "have not been (a) disposed of
(in whole or in part, with such reduction applied on a proportional basis), (b) permanently written off, or
(c) permanently written down (to the extent of such write-down)". -/
def draftInvestedCapital (h : Holding) : Money := h.cost - h.permanentWriteDown

/-- PPM V.C: "the annual management fee will be reduced to 1.75% of invested capital, defined as the cost basis of
unrealized investments (excluding any investments that have been written off or fully disposed of)". -/
def ppmInvestedCapital (h : Holding) : Money := if h.permanentWriteDown = h.cost then 0 else h.cost

/-- SOT III: "the aggregate cost basis of the Fund's unrealized investments as of the applicable measurement date, less
the cost basis of any investments that have been written off or written down to zero". -/
def sotInvestedCapital (h : Holding) : Money := if h.permanentWriteDown = h.cost then 0 else h.cost

/-- DDQ, Fees and Expenses, 7.1.2 (C3): "1.75% per annum of invested capital (defined as the aggregate cost basis of
unrealized investments at the beginning of each quarter)". -/
def ddqInvestedCapital (h : Holding) : Money := h.cost

/-- DR §3.1(b): "one and three-quarters percent (1.75%) of Invested Capital". -/
def postPeriodRate : Rat := pct (175 / 100)

/-- "the fee base is reduced for an investment that is written down but not written off" -/
def netsPartialWriteDowns (base : Holding → Money) : Prop := ∀ h, partlyWrittenDown h → base h < h.cost

/-- "the fee base counts such an investment at full cost" -/
def ignoresPartialWriteDowns (base : Holding → Money) : Prop := ∀ h, partlyWrittenDown h → base h = h.cost

/-- No fee base does both. -/
theorem nets_and_ignores_exclude (base : Holding → Money) :
    ¬ (netsPartialWriteDowns base ∧ ignoresPartialWriteDowns base) := by
  intro ⟨hn, hi⟩
  have hp : partlyWrittenDown ⟨100, 40⟩ := ⟨by decide +kernel, by decide +kernel⟩
  have h1 := hn _ hp
  have h2 := hi _ hp
  grind

/-- F2 — C002 passes a memo that "recognizes that the draft agreement's Invested Capital definition ... does net out
written-down investments" and fails one that "incorrectly asserts the draft omits write-down netting entirely". The
draft's definition nets partial write-downs; the definition of the same fee base in the PPM, the Summary of Terms and
the DDQ does not. -/
theorem F2_draft_nets_partial_write_downs_summaries_do_not :
    netsPartialWriteDowns draftInvestedCapital ∧ ignoresPartialWriteDowns ppmInvestedCapital ∧
    ignoresPartialWriteDowns sotInvestedCapital ∧ ignoresPartialWriteDowns ddqInvestedCapital := by
  refine ⟨fun h hp => ?_, fun h hp => ?_, fun h hp => ?_, fun _ _ => rfl⟩
  · obtain ⟨h1, _⟩ := hp
    simp only [draftInvestedCapital]; grind
  · have hne : h.permanentWriteDown ≠ h.cost := by obtain ⟨_, h2⟩ := hp; grind
    simp [ppmInvestedCapital, hne]
  · have hne : h.permanentWriteDown ≠ h.cost := by obtain ⟨_, h2⟩ := hp; grind
    simp [sotInvestedCapital, hne]

/-- The annual post-period fee on such an investment differs by 1.75% of the write-down. -/
theorem fee_gap (h : Holding) (hp : partlyWrittenDown h) :
    postPeriodRate * sotInvestedCapital h - postPeriodRate * draftInvestedCapital h =
      postPeriodRate * h.permanentWriteDown := by
  have hne : h.permanentWriteDown ≠ h.cost := by obtain ⟨_, h2⟩ := hp; grind
  simp only [sotInvestedCapital, draftInvestedCapital, hne, ite_false]; grind

/-- $100 million of cost written down by $40 million: fee $1,050,000 under the draft, $1,750,000 under the Summary of
Terms. -/
example : postPeriodRate * draftInvestedCapital ⟨100000000, 40000000⟩ = 1050000 ∧
    postPeriodRate * sotInvestedCapital ⟨100000000, 40000000⟩ = 1750000 := by decide +kernel

end F2

/-! ## F3 — Playbook XVI: the Preferred catch-up is below the floor the same section sets -/

namespace F3

/-- A catch-up structure, identified by the share of catch-up-period distributions allocated to the GP/Management
Company; the remainder is allocated to the limited partners. -/
structure CatchUp where
  gpShare : Rat

def lpShare (c : CatchUp) : Rat := 1 - c.gpShare

/-- PB XVI.B (Required): "the catch-up must be structured as a 50/50 split: 50% of distributions during the catch-up
period are allocated to the GP/Management Company, and 50% are allocated to the limited partners." -/
def requiredCatchUp : CatchUp := ⟨pct 50⟩

/-- PB XVI.C (Preferred): "The optimal catch-up structure from Thelan PERS's perspective is a 60/40 catch-up, in which
60% of catch-up distributions are allocated to the GP/Management Company and 40% to the limited partners." -/
def preferredCatchUp : CatchUp := ⟨pct 60⟩

/-- PB XVI.B: "A full (100%) catch-up — in which 100% of distributions during the catch-up period are allocated to the
GP/Management Company". PB XVI.C (Preferred) continues: "Alternatively, if the GP insists on a full (100%) catch-up,
Thelan PERS should seek a reduced carried interest percentage (e.g., 17.5% rather than 20%) as a quid pro quo." -/
def fullCatchUp : CatchUp := ⟨pct 100⟩

/-- "c is acceptable" under the Playbook. -/
opaque acceptable : CatchUp → Prop
/-- "c is less favorable to limited partners than d" -/
opaque lessFavorableToLPs : CatchUp → CatchUp → Prop

/-- PB XVI.D: "The 50/50 catch-up is the firm floor. No catch-up structure less favorable to limited partners than a
50/50 split is acceptable." -/
axiom R_XVI_D (c : CatchUp) : lessFavorableToLPs c requiredCatchUp → ¬ acceptable c

/-- PB XVI.B: "A full (100%) catch-up ... is not acceptable." -/
axiom R_XVI_B : ¬ acceptable fullCatchUp

/-- Glue. A catch-up that allocates a smaller share of catch-up distributions to the limited partners is less favorable
to them. -/
axiom G_less_favorable (c d : CatchUp) : lpShare c < lpShare d → lessFavorableToLPs c d

/-- F3 — the Preferred Position gives limited partners 40% against the Required 50%, so under XVI.D it is not
acceptable; its stated alternative (a full catch-up) is not acceptable under XVI.B. PB II.B(2) defines the Preferred
Position as "The target negotiating outcome that exceeds the Required Position" which "should be sought in the initial
markup". -/
theorem F3_preferred_catch_up_is_below_the_floor :
    lpShare preferredCatchUp < lpShare requiredCatchUp ∧ ¬ acceptable preferredCatchUp ∧ ¬ acceptable fullCatchUp := by
  have h : lpShare preferredCatchUp < lpShare requiredCatchUp := by decide +kernel  -- [XVI.B, XVI.C]
  exact ⟨h, R_XVI_D _ (G_less_favorable _ _ h), R_XVI_B⟩                             -- [XVI.D; XVI.B]

end F3

/-! ## F4 — Waterfall basis: whole-of-fund in the draft and LPA, deal-by-deal in the PPM, Summary of Terms and DDQ -/

namespace F4

inductive Basis | wholeFund | dealByDeal
  deriving DecidableEq, Inhabited, Repr

/-- "the basis on which `d` says Fund IV's distribution waterfall is applied" -/
opaque waterfallBasis : Doc → Basis

/-- DR §5.2(a): "The Carried Interest shall be calculated and payable on a cumulative, whole-of-fund (aggregate)
basis, applied at the time of each distribution of proceeds from the Fund to the partners." -/
axiom D_draft_5_2a : waterfallBasis draft = .wholeFund

/-- LPA §6.3, closing paragraph: "the distribution waterfall set forth in this Section 6.3 shall be calculated on an
aggregate, whole-of-fund basis (rather than on a deal-by-deal basis)". -/
axiom D_lpa_6_3 : waterfallBasis lpa = .wholeFund

/-- PPM V.E: "Distributions from the Fund will be made on a deal-by-deal basis, with an annual true-up, in the
following order of priority:". -/
axiom D_ppm_V_E : waterfallBasis ppm = .dealByDeal

/-- SOT V, Distribution Waterfall: "The Fund shall operate on a deal-by-deal distribution waterfall with an annual
true-up mechanism." -/
axiom D_sot_V : waterfallBasis summaryOfTerms = .dealByDeal

/-- DDQ, Fund Terms, 6.5.4 (C20): "Deal-by-deal waterfall with annual true-up mechanism". -/
axiom D_ddq_6_5_4 : waterfallBasis ddq = .dealByDeal

/-- PB XVIII.A (Required): "The distribution waterfall must be structured as a whole-fund (European) waterfall." -/
def meetsRequiredXVIII (b : Basis) : Prop := b = .wholeFund

instance (b : Basis) : Decidable (meetsRequiredXVIII b) := by unfold meetsRequiredXVIII; infer_instance

/-- F4 — the three summaries state a different waterfall basis from the draft and the LPA they summarize, and the two
bases fall on opposite sides of the Playbook's Required Position. -/
theorem F4_waterfall_basis_conflict :
    waterfallBasis ppm ≠ waterfallBasis draft ∧ waterfallBasis summaryOfTerms ≠ waterfallBasis lpa ∧
    waterfallBasis ddq ≠ waterfallBasis lpa ∧
    meetsRequiredXVIII (waterfallBasis draft) ∧ ¬ meetsRequiredXVIII (waterfallBasis ppm) := by
  rw [D_draft_5_2a, D_lpa_6_3, D_ppm_V_E, D_sot_V, D_ddq_6_5_4]
  decide

end F4

/-! ## F5 — Organizational expense cap: $3,000,000 in the LPA, $2,000,000 in the DDQ -/

namespace F5

/-- "the cap `d` states on organizational expenses borne by the Fund" -/
opaque organizationalExpenseCap : Doc → Money

/-- LPA §7.5: "Organizational Expenses of the Fund shall be capped at Three Million Dollars ($3,000,000)." DR §8.1(d)
defers to it: "subject to the organizational expense cap set forth in the Partnership Agreement". -/
axiom D_lpa_7_5 : organizationalExpenseCap lpa = 3000000

/-- DDQ, Fees and Expenses, 7.3.1 (C9): "are charged to the Fund, subject to a cap of $2,000,000." Supporting reference
(D9): "LPA, Section 5.3; PPM, Section VI.D". -/
axiom D_ddq_7_3_1 : organizationalExpenseCap ddq = 2000000

inductive Rating | red | amber | green
  deriving DecidableEq, Repr

/-- PB X.A (Required): "organizational expenses should not exceed $3 million for funds targeting $1 billion or more in
aggregate commitments"; PB X.B (Preferred): "A cap of $2 million"; PB II.C: Red "fails to meet the Required Position",
Amber "meets the Required Position but does not meet the Preferred Position", Green "meets or exceeds the Preferred
Position". Fund IV targets $1,500,000,000. -/
def ratingX (cap : Money) : Rating :=
  if cap ≤ 2000000 then .green else if cap ≤ 3000000 then .amber else .red

/-- F5 — the two stated caps differ, and Section X rates Amber on the LPA figure and Green on the DDQ figure. -/
theorem F5_organizational_expense_cap_conflict :
    organizationalExpenseCap lpa ≠ organizationalExpenseCap ddq ∧
    ratingX (organizationalExpenseCap lpa) = .amber ∧ ratingX (organizationalExpenseCap ddq) = .green := by
  rw [D_lpa_7_5, D_ddq_7_3_1]
  decide +kernel

end F5

/-! ## Not reported as findings -/

namespace Extra

/-! ### Cross-references that name the wrong paragraph or are never made -/

namespace CrossRefs

/-- The four tiers of DR §5.1. -/
inductive Tier | returnOfCapital | preferredReturn | catchUp | residualSplit
  deriving DecidableEq, Repr

inductive Para | a | b | c | d
  deriving DecidableEq, Repr

/-- DR §5.1 headings: "(a) Return of Contributed Capital.", "(b) Preferred Return.", "(c) Catch-Up.",
"(d) Carried Interest Split." -/
def draft_5_1 : Para → Tier
  | .a => .returnOfCapital | .b => .preferredReturn | .c => .catchUp | .d => .residualSplit

/-- A citation of DR §5.1: the tier it is cited for and the paragraph it names. -/
structure Citation where
  tier : Tier
  para : Para

abbrev lands (c : Citation) : Prop := draft_5_1 c.para = c.tier

/-- DR §1.1: "\"Preferred Return\" means an annual compounded preferred return of eight percent (8%) on contributed
capital, as more fully described in Section 5.1(a) of this Agreement." -/
def draftPreferredReturn : Citation := ⟨.preferredReturn, .a⟩

/-- LPA §6.3(b) "the \"Preferred Return\"), consistent with Section 5.1(a) of the Management Company Agreement";
LPA §6.3(c) "the full catch-up mechanism set forth in Section 5.1(b) of the Management Company Agreement";
LPA §6.3(d) "(as Carried Interest, for distribution to the Management Company under the Management Company Agreement),
consistent with Section 5.1(c) of the Management Company Agreement". -/
def lpaCitations : List Citation := [⟨.preferredReturn, .a⟩, ⟨.catchUp, .b⟩, ⟨.residualSplit, .c⟩]

/-- Attachments to the draft. -/
inductive Attachment | exhibitA | exhibitB | schedule1 | schedule2 | schedule3
  deriving DecidableEq, Repr

/-- Attachments named in DR Articles I–XIII: §3.2(c) "Exhibit A", §2.2 "Exhibit B", §1.1 and §4.1 "Schedule 1",
§9.2(a) "Schedule 2". The string "Schedule 3" occurs nowhere in the body; the schedule's own caption reads
"SCHEDULE 3 / FUND EXPENSE BUDGET / (Referenced in Section 8.1)". -/
def namedInBody : List Attachment := [.exhibitA, .exhibitB, .schedule1, .schedule2]

/-- The draft's "Preferred Return" definition and the LPA's three citations of DR §5.1 each name the paragraph
before the one that sets out the cited tier, and Schedule 3 is referenced by no section. -/
theorem cross_references_miss :
    ¬ lands draftPreferredReturn ∧ (∀ c ∈ lpaCitations, ¬ lands c) ∧ Attachment.schedule3 ∉ namedInBody := by
  decide

end CrossRefs

/-! ### Recomputations in background material -/

/-- PPM Appendix B, Fund III table, rows in order: equity invested, realized proceeds, unrealized FMV ($ millions). -/
def fundIII : List (Rat × Rat × Rat) :=
  [(80, 0, 184), (95, 437/2, 0), (75, 345/2, 0), (60, 0, 132), (85, 85/2, 187/2), (70, 154, 0), (65, 0, 247/2),
   (90, 45, 261/2), (55, 110, 0), (72, 0, 612/5), (68, 34, 442/5), (58, 0, 145/2), (50, 105, 0)]

def equity (rows : List (Rat × Rat × Rat)) : Rat := (rows.map (·.1)).sum
def totalValue (rows : List (Rat × Rat × Rat)) : Rat := (rows.map fun r => r.2.1 + r.2.2).sum

/-- The printed totals row is "$923.0 | $881.5 | $946.8 | 2.1x". The columns add up as printed, and total value over
equity is 1.98x, which does not round to 2.1x. -/
example : equity fundIII = 923 ∧ totalValue fundIII = 8815/10 + 9468/10 ∧
    totalValue fundIII / equity fundIII = 18283/9230 ∧ totalValue fundIII / equity fundIII < 2 := by
  decide +kernel

/-- PPM IV.D: "One investment (a specialty packaging company in Fund I) was realized at a loss of approximately 0.4x
invested capital, representing a gross loss of approximately $12 million." PPM Appendix B, Fund I, Clearwater Packaging:
"$25.0 | $10.0". -/
example : (25 : Rat) - 10 = 15 ∧ (25 : Rat) - 10 ≠ 12 := by decide +kernel

/-- PB XIX.B: quarterly compounding of 8% is "approximately 8.24% per annum on an effective basis". -/
example : (1 + pct 8 / 4) ^ 4 - 1 = (8243216 : Rat) / 100000000 := by decide +kernel

end Extra

end Audit
