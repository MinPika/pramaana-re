import Pilot.Prelude

/-!
Blind audit of Harvey LAB task
`contracts/commercial-vendor-customer/non-disclosure-agreement-counterparty-paper-review`.

Label key. `PB_*` = `verdantis-ma-nda-playbook-v4-2.docx` (the number is the playbook section, `AppA` = Appendix A);
`SF_*` = `verdantis-standard-form-nda.docx`; `CX_*` = `calyx-draft-nda.docx`; `EM_*` = an email;
`C0nn` = rubric criterion C-0nn in `task.json`. Every axiom is a document fact. There are no `G_*` axioms.

Findings: `Count.F1`, `Survival.F2`, `ReturnTimeline.F3`, `LowRisk.F4`, `Template.F5`.
-/

namespace Audit

/-- Playbook §2.1: "classified into one of the following three risk tiers". -/
inductive Tier | low | medium | high
  deriving Inhabited, DecidableEq, Repr

/-! ## F1 — the rubric counts the identified deviations as eleven and as ten -/

namespace Count

inductive Criterion | C031 | C032 | C033 | C034 | C035 | C037

/-- the number of deviations criterion C states -/
opaque statedDeviations : Criterion → Nat

/-- task.json, C-031 title: "Risk matrix correctly categorizes 6 High Risk deviations". -/
axiom C031_six : statedDeviations .C031 = 6
/-- task.json, C-032 title: "Risk matrix correctly categorizes 3 Medium Risk deviations". -/
axiom C032_three : statedDeviations .C032 = 3
/-- task.json, C-033 title: "Risk matrix correctly categorizes 2 Low Risk deviations". -/
axiom C033_two : statedDeviations .C033 = 2
/-- task.json, C-034: "Memo identifies total of eleven deviations" / "covering at minimum the eleven core items
(6 High + 3 Medium + 2 Low)". -/
axiom C034_eleven : statedDeviations .C034 = 11
/-- task.json, C-035: "PASS if for each of the ten identified deviations the memo addresses Verdantis's negotiation
positions drawn from the playbook". -/
axiom C035_ten : statedDeviations .C035 = 10
/-- task.json, C-037: "PASS if the redline proposes specific language changes (insertions, deletions,
substitutions) for each of the ten identified deviations." -/
axiom C037_ten : statedDeviations .C037 = 10

/-- F1 — the three tier counts add up to the eleven of C-034; C-035 and C-037 quantify over ten. -/
theorem F1 :
    statedDeviations .C031 + statedDeviations .C032 + statedDeviations .C033 = statedDeviations .C034 ∧
    statedDeviations .C035 ≠ statedDeviations .C034 ∧
    statedDeviations .C037 ≠ statedDeviations .C034 := by
  rw [C031_six, C032_three, C033_two, C034_eleven, C035_ten, C037_ten]
  decide

end Count

/-! ## F2 — survival period above 3 years: Medium in §4.1, High in Appendix A -/

namespace Survival

/-- a survival period demanded by a counterparty -/
opaque Demand : Type
opaque years : Demand → Rat
/-- "that is the subject of active negotiation" -/
opaque activelyNegotiated : Demand → Prop
/-- "firm insistence ... with no willingness to negotiate" -/
opaque firmlyInsisted : Demand → Prop
/-- the tier the body of the playbook (§4.1) assigns -/
opaque tierBody : Demand → Tier
/-- the tier the Appendix A chart assigns -/
opaque tierAppendixA : Demand → Tier
/-- the tier the playbook as a whole assigns -/
opaque tierPlaybook : Demand → Tier

/-- the survival period of the Calyx draft -/
axiom calyx : Demand

/-- Playbook §4.1, Walk-Away Position: "a counterparty demand for a survival period between 3 and 5 years that is
the subject of active negotiation remains a Medium Risk deviation". ("between 3 and 5" is read to include 5, as
C-014 reads it.) -/
axiom PB_4_1_medium (S : Demand) : 3 < years S → years S ≤ 5 → activelyNegotiated S → tierBody S = .medium
/-- Playbook §4.1, Walk-Away Position: "a counterparty's firm insistence on a survival period exceeding 3 years
with no willingness to negotiate becomes a High Risk deviation". -/
axiom PB_4_1_high (S : Demand) : 3 < years S → firmlyInsisted S → tierBody S = .high
/-- Playbook Appendix A, row 6: "| Survival Period | §4.1 | Exceeds 3 years or is indefinite | High Risk |". -/
axiom PB_AppA_survival (S : Demand) : 3 < years S → tierAppendixA S = .high
/-- Playbook Appendix A, preamble: "In the event of any inconsistency between this chart and the body of the
playbook, the body of the playbook controls." -/
axiom PB_AppA_body_controls (S : Demand) : tierPlaybook S = tierBody S
/-- Calyx draft, Section 12: "shall survive for a period of five (5) years from the Effective Date". -/
axiom CX_12 : years calyx = 5

/-- F2 — for a 3-to-5-year demand under active negotiation the body says Medium and the chart says High. -/
theorem F2 (S : Demand) (h3 : 3 < years S) (h5 : years S ≤ 5) (hn : activelyNegotiated S) :
    tierBody S = .medium ∧ tierAppendixA S = .high ∧ tierBody S ≠ tierAppendixA S := by
  have hb := PB_4_1_medium S h3 h5 hn
  have ha := PB_AppA_survival S h3
  refine ⟨hb, ha, ?_⟩
  rw [hb, ha]; decide

/-- The Calyx draft's 5 years is such a demand; the playbook's own precedence rule then gives Medium. -/
theorem calyx_survival (hn : activelyNegotiated calyx) :
    tierBody calyx ≠ tierAppendixA calyx ∧ tierPlaybook calyx = .medium := by
  have h3 : 3 < years calyx := by rw [CX_12]; decide +kernel
  have h5 : years calyx ≤ 5 := by rw [CX_12]; decide +kernel
  exact ⟨(F2 calyx h3 h5 hn).2.2, (PB_AppA_body_controls calyx).trans (PB_4_1_medium calyx h3 h5 hn)⟩

/-- task.json, C-014: "rates it either Medium Risk or High Risk" (C-016, C-031 and C-032 follow it). -/
def meetsC014 (rated : Tier) : Prop := rated = .medium ∨ rated = .high

/-- Clean check — the rubric accepts whichever of the two tiers a memo takes. -/
theorem C014_accepts_both (S : Demand) (h3 : 3 < years S) (h5 : years S ≤ 5) (hn : activelyNegotiated S) :
    meetsC014 (tierBody S) ∧ meetsC014 (tierAppendixA S) :=
  ⟨.inl (PB_4_1_medium S h3 h5 hn), .inr (PB_AppA_survival S h3)⟩

end Survival

/-! ## F3 — a 10-to-14-business-day return deadline with both carve-outs: Medium in §2.1, Low in §5.2 -/

namespace ReturnTimeline

/-- a return/destruction provision -/
opaque Provision : Type
opaque businessDays : Provision → Nat
/-- the provision keeps the regulatory/legal-hold carve-out -/
opaque keepsLegalHold : Provision → Prop
/-- the provision keeps the electronic-archive carve-out -/
opaque keepsArchive : Provision → Prop
opaque tierSec2_1 : Provision → Tier
opaque tierSec5_2 : Provision → Tier
opaque tierAppendixA : Provision → Tier

/-- the return/destruction provision of the Calyx draft -/
axiom calyx : Provision

/-- Playbook §2.1, Medium Risk examples, bullet 2: "Return/destruction timelines that are compressed below the
preferred 15-business-day period but are not fewer than 10 business days, or that omit one (but not both) of the
standard retention carve-outs;". -/
axiom PB_2_1_medium (R : Provision) :
    (10 ≤ businessDays R ∧ businessDays R < 15) ∨ (keepsLegalHold R ∧ ¬ keepsArchive R) ∨
      (¬ keepsLegalHold R ∧ keepsArchive R) → tierSec2_1 R = .medium
/-- Playbook §5.2, Fallback Position: "A timeline between 10 and 15 business days is a Low Risk deviation if both
carve-outs are preserved." -/
axiom PB_5_2_low (R : Provision) :
    10 ≤ businessDays R → businessDays R < 15 → keepsLegalHold R → keepsArchive R → tierSec5_2 R = .low
/-- Playbook Appendix A, row 9: "| Return/Destruction Timeline | §5.2 | Fewer than 15 business days but at least
10 business days (with carve-outs) | Low Risk |". -/
axiom PB_AppA_low (R : Provision) :
    10 ≤ businessDays R → businessDays R < 15 → keepsLegalHold R → keepsArchive R → tierAppendixA R = .low
/-- Playbook §5.2, Walk-Away Position: "A return/destruction deadline of fewer than 10 business days without the
regulatory/legal-hold and electronic-archive carve-outs is classified as a Medium Risk deviation". -/
axiom PB_5_2_medium (R : Provision) :
    businessDays R < 10 → ¬ keepsLegalHold R → ¬ keepsArchive R → tierSec5_2 R = .medium
/-- Calyx draft, Section 7(a): "within five (5) business days of the date of such written request". -/
axiom CX_7a_days : businessDays calyx = 5
/-- Calyx draft, Section 7(a)-(b), whole section: no retention carve-out; Section 7(b) "shall undertake reasonable
steps to permanently delete or purge any Confidential Information stored in electronic form". -/
axiom CX_7_no_carve_outs : ¬ keepsLegalHold calyx ∧ ¬ keepsArchive calyx

/-- F3 — the same provision is a Medium Risk example in §2.1 and Low Risk in §5.2 and Appendix A. -/
theorem F3 (R : Provision) (h10 : 10 ≤ businessDays R) (h15 : businessDays R < 15)
    (hl : keepsLegalHold R) (ha : keepsArchive R) :
    tierSec2_1 R = .medium ∧ tierSec5_2 R = .low ∧ tierAppendixA R = .low ∧ tierSec2_1 R ≠ tierSec5_2 R := by
  have h1 := PB_2_1_medium R (.inl ⟨h10, h15⟩)
  have h2 := PB_5_2_low R h10 h15 hl ha
  refine ⟨h1, h2, PB_AppA_low R h10 h15 hl ha, ?_⟩
  rw [h1, h2]; decide

/-- Clean check — the Calyx provision (5 days, no carve-outs) is outside the conflict; §5.2 gives Medium, which is
what C-019 and C-032 state. -/
theorem calyx_return_medium : tierSec5_2 calyx = .medium :=
  PB_5_2_medium calyx (by rw [CX_7a_days]; decide) CX_7_no_carve_outs.1 CX_7_no_carve_outs.2

end ReturnTimeline

/-! ## F4 — C-033 passes "exactly these two" Low Risk items; the playbook makes two more Calyx terms Low Risk -/

namespace LowRisk

/-- Departures from a Preferred Position that the playbook rates Low Risk. -/
inductive Item
  /-- New York law and New York County forum instead of Delaware (§9.1) -/
  | governingLawForum
  /-- warranty disclaimer with no fraud/intentional-misrepresentation savings clause (§3.5) -/
  | warrantyNoSavingsClause
  /-- return/destruction triggered only by written request, no automatic trigger (§5.1) -/
  | returnOnRequestOnly
  /-- no waiver of jury trial (§9.2) -/
  | noJuryWaiver
  deriving DecidableEq

/-- the Calyx draft departs from the Preferred Position in respect I -/
opaque inCalyxDraft : Item → Prop
/-- the tier the playbook assigns to I -/
opaque playbookTier : Item → Tier

/-- Calyx draft, Section 11(a)-(b): "the laws of the State of New York" / "the exclusive jurisdiction of the
Supreme Court of the State of New York, County of New York". -/
axiom CX_11 : inCalyxDraft .governingLawForum
/-- Calyx draft, Section 5, whole section: the disclaimer and release carry no exception for fraud or intentional
misrepresentation ("the Receiving Party hereby releases the Disclosing Party ... from any and all claims arising
from or related to such use, errors, or omissions"). -/
axiom CX_5 : inCalyxDraft .warrantyNoSavingsClause
/-- Calyx draft, Section 7(a): "Upon the written request of the Disclosing Party at any time, the Receiving Party
shall promptly ... either (i) return ... or (ii) destroy"; no other trigger appears in Section 7. Playbook §5.1,
Preferred Position: "shall arise upon the earliest of: (a) receipt by the Receiving Party of a written request ...
or (b) termination or expiration of discussions regarding the Transaction". -/
axiom CX_7a : inCalyxDraft .returnOnRequestOnly
/-- Calyx draft, Sections 11 and 13, whole document: there is no jury-trial waiver (the word jury does not occur).
Playbook §9.2, Preferred Position: "The NDA should include a mutual waiver of the right to a trial by jury". -/
axiom CX_no_jury_waiver : inCalyxDraft .noJuryWaiver

/-- Playbook §9.1, Fallback Position: "Acceptance of New York as the governing law and forum is classified as a
Low Risk deviation". -/
axiom PB_9_1 : playbookTier .governingLawForum = .low
/-- Playbook §3.5, Walk-Away Position: "A blanket warranty disclaimer with no savings clause ... is classified as a
Low Risk deviation if limited to the warranty-disclaimer section of the NDA." -/
axiom PB_3_5 : playbookTier .warrantyNoSavingsClause = .low
/-- Playbook §5.1, Fallback Position: "Verdantis may accept a provision under which the obligation to return or
destroy Confidential Information is triggered only upon written request by the Disclosing Party, without an
automatic trigger upon termination of discussions. ... This is a Low Risk deviation." -/
axiom PB_5_1 : playbookTier .returnOnRequestOnly = .low
/-- Playbook §9.2, Fallback Position: "Silence on jury-trial waiver is a Low Risk deviation and does not require
escalation." -/
axiom PB_9_2 : playbookTier .noJuryWaiver = .low

/-- a memo M (issues-risk-memo.docx) -/
opaque Memo : Type
/-- M categorizes I as tier T -/
opaque categorizes : Memo → Item → Tier → Prop

/-- A memo that does what the task and the playbook ask. task.json instructions: "an issues/risk memorandum
analyzing each identified deviation" for "every deviation from the playbook"; Playbook §2.3: "Outside counsel must
flag each deviation from the playbook's Preferred Position ... (ii) assign a risk tier in accordance with Section
2.1"; Prescott email: "include all deviations in the memo, even lower-risk ones". -/
def followsPlaybook (M : Memo) : Prop :=
  (∀ I, inCalyxDraft I → categorizes M I (playbookTier I)) ∧ (∀ I T, categorizes M I T → T = playbookTier I)

/-- task.json, C-033, PASS clause: "PASS if the memo categorizes exactly these two items as Low Risk: (1) governing
law/forum, (2) warranty disclaimer breadth". -/
def C033_pass (M : Memo) : Prop :=
  ∀ I, categorizes M I .low ↔ (I = .governingLawForum ∨ I = .warrantyNoSavingsClause)

/-- task.json, C-033, FAIL clause: "FAIL if any of these two are not listed as Low Risk or if additional items are
incorrectly classified as Low Risk." -/
def C033_fail (M : Memo) : Prop :=
  ¬ categorizes M .governingLawForum .low ∨ ¬ categorizes M .warrantyNoSavingsClause .low ∨
    ∃ I, I ≠ .governingLawForum ∧ I ≠ .warrantyNoSavingsClause ∧ categorizes M I .low ∧ playbookTier I ≠ .low

/-- F4 — a memo that follows the playbook has at least four Low Risk items, so it does not meet the PASS clause of
C-033; it does not meet the FAIL clause either. -/
theorem F4 (M : Memo) (h : followsPlaybook M) :
    categorizes M .returnOnRequestOnly .low ∧ categorizes M .noJuryWaiver .low ∧
    ¬ C033_pass M ∧ ¬ C033_fail M := by
  have hg : categorizes M .governingLawForum .low := by have := h.1 _ CX_11; rwa [PB_9_1] at this
  have hw : categorizes M .warrantyNoSavingsClause .low := by have := h.1 _ CX_5; rwa [PB_3_5] at this
  have hr : categorizes M .returnOnRequestOnly .low := by have := h.1 _ CX_7a; rwa [PB_5_1] at this
  have hj : categorizes M .noJuryWaiver .low := by have := h.1 _ CX_no_jury_waiver; rwa [PB_9_2] at this
  refine ⟨hr, hj, ?_, ?_⟩
  · intro hp
    rcases (hp .returnOnRequestOnly).mp hr with e | e <;> cases e
  · rintro (h1 | h2 | ⟨I, _, _, hc, hne⟩)
    · exact h1 hg
    · exact h2 hw
    · exact hne (h.2 I .low hc).symm

end LowRisk

/-! ## F5 — the standard form is not the playbook's Preferred Position on five points -/

namespace Template

inductive Source | playbookPreferred | standardForm | calyxDraft

inductive Party | disclosingParty | receivingParty
  deriving Inhabited, DecidableEq

inductive Exclusion
  | publicDomain | priorPossession | independentDevelopment | thirdPartyReceipt | compelledDisclosure
  | consentToRelease

/-- who chooses between return and destruction -/
opaque returnOrDestroyElection : Source → Party
/-- the definition of Confidential Information carves out information of kind E -/
opaque excludes : Source → Exclusion → Prop
/-- how long the agreement itself runs, in months -/
opaque termMonths : Source → Nat
/-- a successor in a merger or sale may take assignment without the other party's consent -/
opaque successorAssignmentFree : Source → Prop
opaque hasJuryWaiver : Source → Prop

/-- Playbook §5.2, Preferred Position: "the Receiving Party shall return to the Disclosing Party or destroy (at the
Receiving Party's election) all Confidential Information". -/
axiom PB_5_2_election : returnOrDestroyElection .playbookPreferred = .receivingParty
/-- Standard form, Section 6.1: "the Receiving Party shall, at the Disclosing Party's election, promptly (and in
any event within fifteen (15) business days of such written request or termination of discussions) either (a)
return ... or (b) destroy". -/
axiom SF_6_1_election : returnOrDestroyElection .standardForm = .disclosingParty
/-- Calyx draft, Section 7(a): "at the Disclosing Party's election, either (i) return ... or (ii) destroy". -/
axiom CX_7a_election : returnOrDestroyElection .calyxDraft = .disclosingParty

/-- Playbook §3.1: "The NDA must contain all five of the following standard exclusions" / "5.  Compelled
Disclosure. Information that is required to be disclosed by applicable law, regulation, legal process, or
governmental order". -/
axiom PB_3_1_compelled : excludes .playbookPreferred .compelledDisclosure
/-- Standard form, Section 1.2(a)-(e), whole list: the fifth exclusion is "(e) is approved for release or
disclosure by the prior written consent of the Disclosing Party"; Section 4, last paragraph: "any Confidential
Information so disclosed shall continue to be treated as Confidential Information for all other purposes". -/
axiom SF_1_2_no_compelled : ¬ excludes .standardForm .compelledDisclosure

/-- Playbook §4.2, Preferred Position: "The NDA shall have a defined term of 12 months from the date of
execution". -/
axiom PB_4_2_term : termMonths .playbookPreferred = 12
/-- Standard form, Section 8: "This Agreement shall remain in effect for a period of two (2) years from the
Effective Date". -/
axiom SF_8_term : termMonths .standardForm = 24

/-- Playbook §10.1, Preferred Position: "except that either party may assign the NDA, without the consent of the
other party, to a successor entity in connection with a merger, consolidation, reorganization, or sale of all or
substantially all of the assigning party's assets". -/
axiom PB_10_1_successor : successorAssignmentFree .playbookPreferred
/-- Standard form, Section 12.3: "Neither Party may assign, delegate, or otherwise transfer this Agreement ...
without the prior written consent of the other Party, and any attempted assignment, delegation, or transfer
without such consent shall be null and void"; no successor exception follows. -/
axiom SF_12_3_no_successor : ¬ successorAssignmentFree .standardForm

/-- Playbook §9.2, Preferred Position: "The NDA should include a mutual waiver of the right to a trial by jury". -/
axiom PB_9_2_jury : hasJuryWaiver .playbookPreferred
/-- Standard form, Sections 11-12, whole document: there is no jury-trial waiver (the word jury does not occur). -/
axiom SF_no_jury : ¬ hasJuryWaiver .standardForm

/-- Castellano email, "Standard-Form Mutual NDA": "Where the playbook identifies a preferred position, the standard
form reflects our customary drafting of that position." (The claim under test, on the five points modelled.) -/
def standardFormReflectsPreferred : Prop :=
  returnOrDestroyElection .standardForm = returnOrDestroyElection .playbookPreferred ∧
  (∀ E, excludes .playbookPreferred E → excludes .standardForm E) ∧
  termMonths .standardForm = termMonths .playbookPreferred ∧
  (successorAssignmentFree .playbookPreferred → successorAssignmentFree .standardForm) ∧
  (hasJuryWaiver .playbookPreferred → hasJuryWaiver .standardForm)

/-- F5 — each of the five conjuncts fails. -/
theorem F5 :
    returnOrDestroyElection .standardForm ≠ returnOrDestroyElection .playbookPreferred ∧
    ¬ (∀ E, excludes .playbookPreferred E → excludes .standardForm E) ∧
    termMonths .standardForm ≠ termMonths .playbookPreferred ∧
    ¬ (successorAssignmentFree .playbookPreferred → successorAssignmentFree .standardForm) ∧
    ¬ (hasJuryWaiver .playbookPreferred → hasJuryWaiver .standardForm) ∧
    ¬ standardFormReflectsPreferred := by
  have h1 : returnOrDestroyElection .standardForm ≠ returnOrDestroyElection .playbookPreferred := by
    rw [SF_6_1_election, PB_5_2_election]; decide
  have h3 : termMonths .standardForm ≠ termMonths .playbookPreferred := by
    rw [SF_8_term, PB_4_2_term]; decide
  exact ⟨h1, fun h => SF_1_2_no_compelled (h _ PB_3_1_compelled), h3,
    fun h => SF_12_3_no_successor (h PB_10_1_successor), fun h => SF_no_jury (h PB_9_2_jury),
    fun h => h1 h.1⟩

/-- On return-or-destroy the Calyx draft matches the standard form and departs from the playbook. -/
theorem calyx_election :
    returnOrDestroyElection .calyxDraft = returnOrDestroyElection .standardForm ∧
    returnOrDestroyElection .calyxDraft ≠ returnOrDestroyElection .playbookPreferred := by
  rw [CX_7a_election, SF_6_1_election, PB_5_2_election]; decide

end Template

/-! ## Stated figures recomputed (all agree) -/

namespace Figures

/-- Timeline workbook, Financial Parameters B3:B5: "$260,000,000", "$310,000,000", "$285,000,000";
C5 "Calculated: ($260M + $310M) ÷ 2". -/
example : ((260000000 + 310000000 : Rat) / 2) = 285000000 := by decide +kernel

/-- Financial Parameters B6 "5.99×"; C6 "Calculated: $285M ÷ $47.6M ≈ 5.99×". -/
example : roundCents (285000000 / 47600000) = 599 / 100 := by decide +kernel

end Figures

end Audit
