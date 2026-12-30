import Pilot.Prelude
import Pilot.ProductionLog

/-!
Audit of Harvey LAB task `tax/draft-markup-of-proposed-stipulation-of-facts`
(*Ridgeline Manufacturing, Inc. v. Commissioner*, Docket No. 14832-23).

Label key: `stip` = `irs-proposed-stipulation.docx` (the draft under review); `chron` =
`ridgeline-fact-chronology.docx`; `msa` = `management-services-agreement.docx`; `study` =
`re-credit-study-summary.docx`; `nod` = `notice-of-deficiency.docx`; `log` = `discovery-production-log.xlsx`;
`email` = `hayworth-markup-instructions.eml`; `C-0xx` = rubric criterion.

Result. Pass 2 found no criterion that conflicts with the documents, the instructions or another criterion (36
criteria, 30 of them pinning a value; the checks that reduce to arithmetic are in the last section). Every finding
below is a conflict between two source passages. Each is stated as: no state of affairs makes both passages true.

Finding F11 (Production Summary arithmetic) is `ProductionLog.summary_understates_production`.
-/

namespace Audit

/-! ## Vocabulary -/

/-! Dates are written `yyyymmdd` as `Nat` (`20210104` is 4 January 2021), so the order on `Nat` is date order.
A page of the `RMI-` Bates series is its number (`RMI-000301` is `301`). -/

/-- "a state of affairs w": one way the facts of the matter could be. -/
opaque World : Type

/-- The passages compared. Each is quoted in the axiom that reads it. -/
inductive Passage
  | chron_VIA_source | log_rows21_23 | stip_exhibits8_10
  | msa_amendment1_s1 | log_K22
  | msa_4_1 | chron_VIA_rate
  | stip_19 | chron_II_vasquez
  | chron_VIC_2021 | chron_VII_exam
  | stip_48 | log_D38
  | stip_41 | log_row56
  | study_cover | study_s11
  | study_6_1 | chron_IVD_helios | study_7_1 | chron_IVD_nexus
  | study_5 | chron_IVD_artemis
  | stip_exhibits2_4 | log_rows7_9

/-- "what passage P says is the case in w" -/
opaque holds : Passage → World → Prop

/-- Two passages that no state of affairs makes true together. -/
def cannotBothHold (p q : Passage) : Prop := ¬ ∃ w, holds p w ∧ holds q w

open Passage

/-! ## F1 — three Bates numberings for the Management Services Agreement and its amendments -/

inductive Record | msa | amendment1 | amendment2

/-- First and last Bates page of a record. -/
opaque batesFirst : World → Record → Nat
opaque batesLast : World → Record → Nat

/-- chron, Section VI.A, source line: "Source: Management Services Agreement (Bates RMI-001500); Amendment No. 1
(Bates RMI-001520); Amendment No. 2 (Bates RMI-001535); client interview with Cavanaugh (April 28, 2025)."
(repeated in the Section VI.A note, Section X item 3 and Section XI items 5–7). Read as: the cited page is a page
of the record. -/
axiom chron_VIA_bates (w : World) : holds chron_VIA_source w →
    (batesFirst w .msa ≤ 1500 ∧ 1500 ≤ batesLast w .msa) ∧
    (batesFirst w .amendment1 ≤ 1520 ∧ 1520 ≤ batesLast w .amendment1) ∧
    (batesFirst w .amendment2 ≤ 1535 ∧ 1535 ≤ batesLast w .amendment2)

/-- log, sheet "Production Log", rows 21–23, columns A–C: "RMI-000301 | RMI-000320 | Management Services Agreement
between Ridgeline Manufacturing, Inc. and Cavanaugh Aerospace Consulting, LLC, dated January 15, 2016";
"RMI-000321 | RMI-000328 | Amendment No. 1 to Management Services Agreement, dated March 1, 2018 — scope of
services expansion"; "RMI-000329 | RMI-000335 | Amendment No. 2 to Management Services Agreement, dated December
10, 2020 — rate increase to $55,000/month effective January 1, 2021". -/
axiom log_rows21_23_bates (w : World) : holds log_rows21_23 w →
    batesFirst w .msa = 301 ∧ batesLast w .msa = 320 ∧
    batesFirst w .amendment1 = 321 ∧ batesLast w .amendment1 = 328 ∧
    batesFirst w .amendment2 = 329 ∧ batesLast w .amendment2 = 335

/-- stip, Exhibit Schedule: "Exhibit 8-S | Management Services Agreement between Ridgeline Manufacturing, Inc. and
Cavanaugh Aerospace Consulting, LLC | January 15, 2016 | RMI-001001 – RMI-001024"; "Exhibit 9-S | Amendment No. 1
to Management Services Agreement | March 1, 2018 | RMI-001025 – RMI-001031"; "Exhibit 10-S | Amendment No. 2 to
Management Services Agreement | December 10, 2020 | RMI-001032 – RMI-001038". -/
axiom stip_exhibits8_10_bates (w : World) : holds stip_exhibits8_10 w →
    batesFirst w .msa = 1001 ∧ batesLast w .msa = 1024 ∧
    batesFirst w .amendment1 = 1025 ∧ batesLast w .amendment1 = 1031 ∧
    batesFirst w .amendment2 = 1032 ∧ batesLast w .amendment2 = 1038

/-- F1 — the chronology, the production log and the stipulation's Exhibit Schedule each put the Management
Services Agreement (and each amendment) at a different Bates location. -/
theorem F1_msa_bates_three_ways :
    cannotBothHold chron_VIA_source log_rows21_23 ∧
    cannotBothHold chron_VIA_source stip_exhibits8_10 ∧
    cannotBothHold log_rows21_23 stip_exhibits8_10 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨w, hc, hl⟩
    have := chron_VIA_bates w hc; have := log_rows21_23_bates w hl; omega
  · intro ⟨w, hc, hs⟩
    have := chron_VIA_bates w hc; have := stip_exhibits8_10_bates w hs; omega
  · intro ⟨w, hl, hs⟩
    have := log_rows21_23_bates w hl; have := stip_exhibits8_10_bates w hs; omega

/-- stip Exhibit Schedule against the log for every `RMI-` exhibit: (exhibit number, schedule range, log range).
Log rows: 1-S row 2; 2-S–4-S rows 7–9; 5-S–7-S rows 10–12; 8-S–10-S rows 21–23; 11-S row 4; 14-S row 38;
15-S row 26; 16-S–19-S rows 14–17; 20-S row 13. -/
def exhibitSchedule : List (Nat × (Nat × Nat) × (Nat × Nat)) := [
  (1, (1, 18), (1, 3)), (2, (19, 87), (17, 35)), (3, (88, 154), (36, 54)), (4, (155, 226), (55, 73)),
  (5, (227, 241), (74, 82)), (6, (242, 258), (83, 91)), (7, (259, 277), (92, 100)),
  (8, (1001, 1024), (301, 320)), (9, (1025, 1031), (321, 328)), (10, (1032, 1038), (329, 335)),
  (11, (1039, 1047), (9, 11)), (14, (2500, 2578), (571, 590)), (15, (2579, 2641), (386, 410)),
  (16, (3001, 3089), (121, 145)), (17, (3090, 3198), (146, 180)), (18, (3199, 3280), (181, 210)),
  (19, (3281, 3340), (211, 230)), (20, (3341, 3420), (101, 120))]

/-- Supporting F1: no `RMI-` exhibit in the Exhibit Schedule carries the range the production log gives it, and
exhibits 14-S to 20-S sit on pages the log does not list at all (it lists nothing between RMI-002115 and
RMI-003421, nor between RMI-001280 and RMI-002100). -/
theorem exhibit_schedule_matches_no_log_range :
    exhibitSchedule.all (fun e => e.2.1 != e.2.2) = true ∧
    ((exhibitSchedule.filter (fun e => 14 ≤ e.1)).all fun e =>
      ProductionLog.logRows.all fun d => d.2.1 < e.2.1.1 || e.2.1.2 < d.1) = true := by
  decide +kernel

/-! ## F2 — what Amendment No. 1 added -/

inductive Service
  | tradeShowRepresentation | technicalProposalWriting | supplyChainAdvisory | governmentContractingCompliance

/-- "Amendment No. 1 expanded the scope of Services to include S" -/
opaque addedByAmendment1 : World → Service → Prop

/-- msa, Amendment No. 1, Section 1: "Section 2 of the Agreement is hereby amended to add the following new
subsections immediately following Section 2.4: 2.6 Supply Chain Advisory Services. … 2.7 Government Contracting
Compliance Support. …"; Section 2: "Except as specifically amended hereby, all terms and conditions of the
Agreement shall remain in full force and effect". (Trade shows and proposals are Sections 2.3 "Trade Show and
Industry Representation" and 2.2 "Technical Proposal Development" of the Agreement of January 15, 2016.) -/
axiom msa_amendment1_adds (w : World) : holds msa_amendment1_s1 w →
    ∀ S, addedByAmendment1 w S → S = .supplyChainAdvisory ∨ S = .governmentContractingCompliance

/-- log, sheet "Production Log", K22: "Expanded scope to include trade show representation and technical proposal
writing; rate unchanged at $45,000/mo" (and K47: "Trade show representation services per MSA Amendment No. 1"). -/
axiom log_K22_adds (w : World) : holds log_K22 w →
    addedByAmendment1 w .tradeShowRepresentation ∧ addedByAmendment1 w .technicalProposalWriting

/-- F2 — the production log says Amendment No. 1 added trade show representation and technical proposal writing;
the amendment adds supply chain advisory and government contracting compliance support and nothing else. -/
theorem F2_amendment1_scope : cannotBothHold msa_amendment1_s1 log_K22 := by
  intro ⟨w, hm, hl⟩
  rcases msa_amendment1_adds w hm _ (log_K22_adds w hl).1 with h | h <;> cases h

/-! ## F3 — when the monthly fee is payable -/

inductive DueDay | firstBusinessDay | lastBusinessDay
  deriving Inhabited, DecidableEq

/-- "the day of each calendar month on which the Monthly Fee is payable" -/
opaque monthlyFeeDue : World → DueDay

/-- msa, Section 4.1: "The Company shall pay the Consultant a monthly fee of Forty-Five Thousand Dollars
($45,000.00), payable on the first business day of each calendar month during the Term of this Agreement (the
"Monthly Fee")." (Amendment No. 2, Section 1, restates 4.1 with the same day.) -/
axiom msa_4_1_due (w : World) : holds msa_4_1 w → monthlyFeeDue w = .firstBusinessDay

/-- chron, Section VI.A: "The initial monthly compensation rate under the MSA was $45,000 per month, payable in
arrears on the last business day of each calendar month." -/
axiom chron_VIA_due (w : World) : holds chron_VIA_rate w → monthlyFeeDue w = .lastBusinessDay

/-- F3 — the chronology's account of the MSA payment term is not the term in the MSA. -/
theorem F3_monthly_fee_due_day : cannotBothHold msa_4_1 chron_VIA_rate := by
  intro ⟨w, hm, hc⟩
  have h := (msa_4_1_due w hm).symm.trans (chron_VIA_due w hc)
  cases h

/-! ## F4 — since when Dr. Vasquez has been Director of Engineering -/

/-- "the year since which Dr. Vasquez has served as Director of Engineering" -/
opaque vasquezDirectorSince : World → Nat

/-- stip, Paragraph 19: "Dr. Lena Vasquez has served as Petitioner's Director of Engineering since 2010." -/
axiom stip_19_since (w : World) : holds stip_19 w → vasquezDirectorSince w = 2010

/-- chron, Section II: "She joined Ridgeline in 2010 as a senior engineer and was promoted to Director of
Engineering in 2013." -/
axiom chron_II_since (w : World) : holds chron_II_vasquez w → vasquezDirectorSince w = 2013

/-- F4 — Paragraph 19 dates the directorship from 2010; the chronology from 2013. No criterion covers it. -/
theorem F4_vasquez_director_since : cannotBothHold stip_19 chron_II_vasquez := by
  intro ⟨w, hs, hc⟩
  have := stip_19_since w hs; have := chron_II_since w hc; omega

/-! ## Events and dates (F5, F6, F8, F10) -/

inductive Event
  | clockifyImplemented | counselRecommendation | appealProcessBegan | examinationCommenced
  | prescottReportDated | prescottReportDelivered
  | studyReportDated | petitionFiled
  | artemisCompleted

opaque dateOf : World → Event → Nat
/-- "x was prompted by y" -/
opaque promptedBy : World → Event → Event → Prop

/-! ## F5 — Clockify (January 2021) prompted by advice given during the administrative appeal -/

/-- chron, Section VI.C, "2021:": "Effective January 2021, Ridgeline implemented a time-tracking system using
Clockify software." (log K92: "System audit trail confirms Clockify time-tracking implemented in January 2021".) -/
axiom chron_VIC_implemented (w : World) : holds chron_VIC_2021 w →
    20210101 ≤ dateOf w .clockifyImplemented ∧ dateOf w .clockifyImplemented ≤ 20210131

/-- chron, Section VI.C, next sentence: "The implementation was prompted in part by recommendations from Hayworth
& Linden LLP during the administrative appeal process and in part by Ridgeline's own recognition that better
documentation practices were needed." -/
axiom chron_VIC_prompted (w : World) : holds chron_VIC_2021 w →
    promptedBy w .clockifyImplemented .counselRecommendation ∧
    dateOf w .appealProcessBegan ≤ dateOf w .counselRecommendation

/-- chron, Section VII: "April 6, 2022: The IRS commenced its examination of Ridgeline's federal income tax returns
for the 2019, 2020, and 2021 tax years." (The same section dates the 30-day letter March 15, 2023 and the protest
"with the IRS Office of Appeals" April 12, 2023.) -/
axiom chron_VII_examination (w : World) : holds chron_VII_exam w → dateOf w .examinationCommenced = 20220406

/-- Glue: what prompts an event does not come after it. -/
axiom G_prompt_precedes (w : World) (x y : Event) : promptedBy w x y → dateOf w y ≤ dateOf w x

/-- Glue: the administrative appeal of an examination does not begin before the examination does. -/
axiom G_appeal_after_examination (w : World) :
    dateOf w .examinationCommenced ≤ dateOf w .appealProcessBegan

/-- F5 — a January 2021 implementation cannot have been prompted by recommendations made during an administrative
appeal of an examination that commenced on April 6, 2022. -/
theorem F5_clockify_prompted_by_later_advice : cannotBothHold chron_VIC_2021 chron_VII_exam := by
  intro ⟨w, hc, he⟩
  have h1 := chron_VIC_implemented w hc
  have ⟨hp, h2⟩ := chron_VIC_prompted w hc
  have h3 := chron_VII_examination w he
  have h4 := G_prompt_precedes w _ _ hp
  have h5 := G_appeal_after_examination w
  omega

/-! ## F6 — when the Prescott Valuation Group report was delivered -/

/-- stip, Paragraph 48: "Prescott Valuation Group delivered its report to Petitioner on or about September 15,
2022." (Exhibit Schedule, 14-S: "September 15, 2022 (approx.)".) "On or about" is read as: within September 2022. -/
axiom stip_48_delivered (w : World) : holds stip_48 w →
    20220901 ≤ dateOf w .prescottReportDelivered ∧ dateOf w .prescottReportDelivered ≤ 20220930

/-- log, sheet "Production Log", row 38: C38 "Prescott Valuation Group — Compensation Reasonableness Study for CAC
Management Services Agreement", D38 (Document Date) "2022-11-15". -/
axiom log_D38_dated (w : World) : holds log_D38 w → dateOf w .prescottReportDated = 20221115

/-- Glue: a report is not delivered before the date it bears. -/
axiom G_delivered_after_dated (w : World) :
    dateOf w .prescottReportDated ≤ dateOf w .prescottReportDelivered

/-- F6 — Paragraph 48 has the Prescott report delivered about September 15, 2022; the production log dates the
report November 15, 2022. The email asks that any reference to the study be checked; no criterion covers it. -/
theorem F6_prescott_report_date : cannotBothHold stip_48 log_D38 := by
  intro ⟨w, hs, hl⟩
  have := stip_48_delivered w hs; have := log_D38_dated w hl; have := G_delivered_after_dated w
  omega

/-! ## F7 — where CAC's office is -/

inductive Address | eastAerospaceBlvd4710 | northOracleRd4850
  deriving Inhabited, DecidableEq

opaque cacPrincipalBusinessAddress : World → Address
opaque cacOfficeSpace : World → Address

/-- stip, Paragraph 41: "CAC's principal business address is 4710 East Aerospace Boulevard, Suite B, Tucson, AZ
85756, which is located in the same building as Petitioner's principal place of business." (Same address in the
msa preamble and in chron Section I: "co-located with Ridgeline Manufacturing's facility and consists of a separate
office suite within the same building complex".) -/
axiom stip_41_address (w : World) : holds stip_41 w → cacPrincipalBusinessAddress w = .eastAerospaceBlvd4710

/-- log, sheet "Production Log", row 56: C56 "Office lease agreement — Suite B, 4850 N. Oracle Rd., Tucson, AZ (CAC
office space), 2016-2022"; K56 "Separate office space leased by CAC; $2,200/month; 900 sq ft". -/
axiom log_row56_address (w : World) : holds log_row56 w → cacOfficeSpace w = .northOracleRd4850

/-- Glue: the "Suite B" that is CAC's office space is the "Suite B" that is its principal business address. -/
axiom G_cac_office_is_principal_address (w : World) : cacOfficeSpace w = cacPrincipalBusinessAddress w

/-- F7 — CAC's Suite B is in Ridgeline's building at 4710 East Aerospace Boulevard (stipulation, MSA, chronology)
and at 4850 N. Oracle Rd. under a lease running 2016–2022 (production log). -/
theorem F7_cac_office_address : cannotBothHold stip_41 log_row56 := by
  intro ⟨w, hs, hl⟩
  have h := (stip_41_address w hs).symm.trans ((G_cac_office_is_principal_address w).symm.trans
    (log_row56_address w hl))
  cases h

/-! ## F8 — a report dated September 30, 2022 that recounts events of 2023 -/

/-- study, cover: "Date of Report: September 30, 2022" (Certification block: "Date: September 30, 2022"). -/
axiom study_cover_dated (w : World) : holds study_cover w → dateOf w .studyReportDated = 20220930

/-- study, Section 11: "The IRS issued Statutory Notices of Deficiency on August 22, 2023. Ridgeline filed a timely
petition with the United States Tax Court on November 17, 2023 (Docket No. 14832-23, assigned to the calendar of
the Honorable Patricia L. Underwood)." -/
axiom study_s11_petition (w : World) : holds study_s11 w → dateOf w .petitionFiled = 20231117

/-- Glue: a report that recounts an event as having happened bears a date no earlier than the event. -/
axiom G_report_postdates_recounted (w : World) : holds study_s11 w →
    dateOf w .petitionFiled ≤ dateOf w .studyReportDated

/-- F8 — the credit study is dated September 30, 2022 and reports the notices of deficiency of August 22, 2023 and
the petition of November 17, 2023 as past events. -/
theorem F8_study_date_precedes_its_contents : cannotBothHold study_cover study_s11 := by
  intro ⟨w, hc, hs⟩
  have := study_cover_dated w hc; have := study_s11_petition w hs
  have := G_report_postdates_recounted w hs
  omega

/-! ## F9 — who led Project Helios and Project Nexus -/

inductive Person | vasquez | okamoto
inductive Project | helios | nexus

/-- "P was led by X" -/
opaque ledBy : World → Project → Person → Prop

/-- study, Section 6.1 (Project Helios): "Kevin Okamoto served as project lead, supported by a team of four
engineers in 2019, three in 2020, and six in 2021." -/
axiom study_6_1_lead (w : World) : holds study_6_1 w → ledBy w .helios .okamoto

/-- chron, Section IV.D (Project Helios): "Led by Dr. Vasquez with Kevin Okamoto serving as project coordinator."
(Section II: "the project coordinator (under Dr. Vasquez's supervision) for portions of Project Helios".) -/
axiom chron_IVD_helios_lead (w : World) : holds chron_IVD_helios w → ledBy w .helios .vasquez

/-- study, Section 7.1 (Project Nexus): "Dr. Lena Vasquez served as project lead (following the completion of
Project Artemis in Q3 2020), supported by a team of three engineers and two software developers." -/
axiom study_7_1_lead (w : World) : holds study_7_1 w → ledBy w .nexus .vasquez

/-- chron, Section IV.D (Project Nexus): "Led by Kevin Okamoto." (Section II: "Okamoto served as the project lead on
Project Nexus and Project Vanguard".) -/
axiom chron_IVD_nexus_lead (w : World) : holds chron_IVD_nexus w → ledBy w .nexus .okamoto

/-- Glue: a project has one lead. -/
axiom G_one_lead (w : World) (P : Project) (X Y : Person) : ledBy w P X → ledBy w P Y → X = Y

/-- F9 — the credit study and the chronology swap the leads of Projects Helios and Nexus. -/
theorem F9_project_leads_swapped :
    cannotBothHold study_6_1 chron_IVD_helios ∧ cannotBothHold study_7_1 chron_IVD_nexus := by
  refine ⟨?_, ?_⟩
  · intro ⟨w, hs, hc⟩
    cases G_one_lead w _ _ _ (study_6_1_lead w hs) (chron_IVD_helios_lead w hc)
  · intro ⟨w, hs, hc⟩
    cases G_one_lead w _ _ _ (study_7_1_lead w hs) (chron_IVD_nexus_lead w hc)

/-! ## F10 — when Project Artemis was completed -/

/-- study, Section 5.3: "Project Artemis was completed in Q3 2020; no QREs are claimed for 2021." (Section 5.1:
"active from 2018 through the third quarter of 2020".) Q3 of a calendar year is July 1 – September 30. -/
axiom study_5_completed (w : World) : holds study_5 w →
    20200701 ≤ dateOf w .artemisCompleted ∧ dateOf w .artemisCompleted ≤ 20200930

/-- chron, Section IV.D (Project Artemis): "Led by Dr. Vasquez. Completed December 2020." -/
axiom chron_IVD_completed (w : World) : holds chron_IVD_artemis w →
    20201201 ≤ dateOf w .artemisCompleted ∧ dateOf w .artemisCompleted ≤ 20201231

/-- F10 — Project Artemis was completed in the third quarter of 2020 (credit study) and in December 2020
(chronology). -/
theorem F10_artemis_completion : cannotBothHold study_5 chron_IVD_artemis := by
  intro ⟨w, hs, hc⟩
  have := study_5_completed w hs; have := chron_IVD_completed w hc; omega

/-! ## F12 — when the Forms 1120 were filed -/

inductive TaxYear | ty2019 | ty2020 | ty2021

opaque form1120Filed : World → TaxYear → Nat
/-- The "Document Date" the production log gives the return. -/
opaque form1120DocumentDate : World → TaxYear → Nat

/-- stip, Exhibit Schedule, 2-S to 4-S, Date column: "Filed October 15, 2020"; "Filed October 15, 2021"; "Filed
October 15, 2022". -/
axiom stip_exhibits2_4_filed (w : World) : holds stip_exhibits2_4 w →
    form1120Filed w .ty2019 = 20201015 ∧ form1120Filed w .ty2020 = 20211015 ∧
    form1120Filed w .ty2021 = 20221015

/-- log, sheet "Production Log", rows 7–9: D7 "2020-09-15", K7 "Filed on extension; revenue $38,400,000"; D8
"2021-09-15", K8 "Filed on extension; revenue $31,200,000"; D9 "2022-09-15", K9 "Filed on extension; revenue
$44,600,000". -/
axiom log_rows7_9_dated (w : World) : holds log_rows7_9 w →
    form1120DocumentDate w .ty2019 = 20200915 ∧ form1120DocumentDate w .ty2020 = 20210915 ∧
    form1120DocumentDate w .ty2021 = 20220915

/-- Glue: the document date the log gives a filed return is its filing date. -/
axiom G_return_dated_when_filed (w : World) (y : TaxYear) : form1120DocumentDate w y = form1120Filed w y

/-- F12 — the Exhibit Schedule has each Form 1120 filed on October 15; the production log dates each one
September 15 of the same year. -/
theorem F12_form1120_filing_dates : cannotBothHold stip_exhibits2_4 log_rows7_9 := by
  intro ⟨w, hs, hl⟩
  have := stip_exhibits2_4_filed w hs; have := log_rows7_9_dated w hl
  have := G_return_dated_when_filed w .ty2019
  omega

/-! ## Pass 2 — pinned values that reduce to arithmetic (all agree; no finding)

The remaining pinned values are quotes, paragraph numbers, dates and Bates ranges; each was looked up and agrees
(tally in `findings.json`). -/

/-- stip Paragraphs 24–26 = nod Attachment row "R&E Credits — QREs Claimed" = study Table 9-1 "Total QREs". -/
def qreClaimed : TaxYear → Money
  | .ty2019 => 1980000 | .ty2020 => 2640000 | .ty2021 => 3800000

/-- nod, "SUMMARY OF DEFICIENCIES AND PENALTIES", column "Deficiency in Income Tax" (= stip Paragraph 49). -/
def deficiency : TaxYear → Money
  | .ty2019 => 1420000 | .ty2020 => 1267000 | .ty2021 => 1600000

/-- nod, "Penalty Computation": "equal to 20 percent of the portion of the underpayment". -/
def penalty (y : TaxYear) : Money := pct 20 * deficiency y

/-- C-001, C-002, C-003: Paragraph 23 prints $8,240,000; the three years add to $8,420,000; the gap is $180,000. -/
theorem rubric_qre_total :
    qreClaimed .ty2019 + qreClaimed .ty2020 + qreClaimed .ty2021 = 8420000 ∧
    (8420000 : Money) - 8240000 = 180000 := by
  simp only [qreClaimed]; grind

/-- C-020, C-021, C-034: the 2021 penalty is $320,000, not Paragraph 51's $412,000. Paragraph 52's total of
$949,400 carries the same error (the notice's total is $857,400); no criterion asks for it. -/
theorem rubric_penalty_2021 :
    penalty .ty2021 = 320000 ∧ penalty .ty2021 ≠ 412000 ∧
    penalty .ty2019 + penalty .ty2020 + penalty .ty2021 = 857400 ∧
    penalty .ty2019 + penalty .ty2020 + 412000 = 949400 := by
  simp only [penalty, deficiency, pct]; grind

/-- C-017, C-031: at 20% of the claimed QREs the regular credit is $1,684,000 (chron IV.B, study Section 3); the
comparison computation at 14% gives $805,933 (chron IV.B, to the dollar). -/
theorem rubric_credit_methods :
    pct 20 * (qreClaimed .ty2019 + qreClaimed .ty2020 + qreClaimed .ty2021) = 1684000 ∧
    pct 14 * (1980000 - 1420000 / 2) = 177800 ∧ pct 14 * (2640000 - 1700000 / 2) = 250600 ∧
    (177800 : Money) + 250600 + 377533 = 805933 ∧ (805933 : Money) ≠ 1684000 := by
  simp only [qreClaimed, pct]; grind

/-- C-025: RMI-003421 through RMI-003467 is 47 pages (chron VI.C "a total of 47 pages"; log Summary row 16). -/
theorem rubric_clockify_bates : ProductionLog.span 3421 3467 = 47 := by decide

end Audit
