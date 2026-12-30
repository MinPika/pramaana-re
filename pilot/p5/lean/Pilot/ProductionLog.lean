/-!
`discovery-production-log.xlsx`: the row listing and the Production Summary sheet, recomputed.

Bates numbers are written without the prefix (`RMI-000301` is `301`); dates are `yyyymmdd`.
-/

namespace ProductionLog

/-- Sheet "Production Log", rows 2–92 (identical in sheet "Detailed Row Listing"): columns A "Bates Begin",
B "Bates End", I "Date Produced". -/
def logRows : List (Nat × Nat × Nat) := [
  (1, 3, 20240415), (4, 8, 20240415), (9, 11, 20240415), (12, 14, 20240415),
  (15, 16, 20240415), (17, 35, 20240415), (36, 54, 20240415), (55, 73, 20240415),
  (74, 82, 20240422), (83, 91, 20240422), (92, 100, 20240422), (101, 120, 20240422),
  (121, 145, 20240506), (146, 180, 20240506), (181, 210, 20240506), (211, 230, 20240513),
  (231, 260, 20240520), (261, 280, 20240520), (281, 300, 20240520), (301, 320, 20240603),
  (321, 328, 20240603), (329, 335, 20240603), (336, 360, 20240603), (361, 385, 20240603),
  (386, 410, 20240610), (411, 435, 20240610), (436, 445, 20240617), (446, 455, 20240617),
  (456, 467, 20240617), (468, 475, 20240624), (476, 490, 20240624), (491, 510, 20240701),
  (511, 530, 20240701), (531, 540, 20240701), (541, 548, 20240701), (549, 570, 20240701),
  (571, 590, 20240715), (591, 610, 20240624), (611, 630, 20240722), (631, 645, 20240722),
  (646, 680, 20240722), (681, 700, 20240729), (701, 715, 20240729), (716, 730, 20240729),
  (731, 750, 20240624), (751, 770, 20240617), (771, 790, 20240617), (791, 810, 20240617),
  (811, 830, 20240415), (831, 850, 20240610), (851, 860, 20240415), (861, 870, 20240415),
  (871, 880, 20240624), (881, 890, 20240624), (891, 905, 20240624), (906, 915, 20240624),
  (916, 930, 20240520), (931, 945, 20240520), (946, 960, 20240520), (961, 975, 20240520),
  (976, 990, 20240722), (991, 1005, 20240415), (1006, 1020, 20240520), (1021, 1035, 20240520),
  (1036, 1050, 20240701), (1051, 1065, 20240701), (1066, 1080, 20240415), (1081, 1095, 20240624),
  (1096, 1110, 20240520), (1111, 1125, 20240520), (1126, 1140, 20240617), (1141, 1155, 20240610),
  (1156, 1170, 20240415), (1171, 1185, 20240603), (1186, 1200, 20240603), (1201, 1210, 20240610),
  (1211, 1220, 20240624), (1221, 1230, 20240624), (1231, 1245, 20240624), (1246, 1255, 20240624),
  (1256, 1265, 20240624), (1266, 1280, 20240701), (2100, 2102, 20240617), (2103, 2106, 20240617),
  (2107, 2109, 20240617), (2110, 2112, 20240617), (2113, 2115, 20240617), (3421, 3432, 20240617),
  (3433, 3444, 20240617), (3445, 3456, 20240617), (3457, 3467, 20240617)]

/-- Sheet "Production Summary", rows 2–16: column B "Bates Range (Approx.)" as (first, last), column C "Number of
Pages", column D "Number of Documents" (row 16 prints "4 groups"). -/
def summaryRows : List (Nat × Nat × Nat × Nat) := [
  (1, 16, 16, 4),           -- row 2: Corporate Formation & Governance
  (17, 100, 84, 6),         -- row 3: Federal Tax Returns (Ridgeline)
  (101, 280, 180, 8),       -- row 4: R&E Credit Study & Project Files
  (301, 335, 35, 3),        -- row 5: Management Services Agreement & Amendments
  (336, 467, 132, 7),       -- row 6: CAC Payment Records & Banking
  (468, 490, 23, 2),        -- row 7: CEO Employment & Compensation
  (491, 570, 80, 5),        -- row 8: IRS Examination Records
  (571, 590, 20, 1),        -- row 9: Prescott Valuation Group Report
  (591, 680, 90, 5),        -- row 10: Personnel & Employment Records (Ridgeline)
  (681, 730, 50, 3),        -- row 11: DPAD/§199/§199A Workpapers
  (731, 810, 80, 4),        -- row 12: Customer Contracts, Trade Shows & Proposals
  (811, 850, 40, 2),        -- row 13: State Tax Returns & CAC Tax Returns
  (851, 1280, 128, 22),     -- row 14: Additional Corporate & Insurance Records
  (2100, 2115, 16, 5),      -- row 15: CAC Employment Records (Rosa Delgado)
  (3421, 3467, 47, 4)       -- row 16: 2021 Clockify Time Records
  ]

/-- Row 14, "Additional Corporate & Insurance Records | RMI-000851 — RMI-001280 | 128 | 22". -/
def additionalRecords : Nat × Nat × Nat × Nat := (851, 1280, 128, 22)

/-- Row 17, "TOTAL PRODUCTION | RMI-000001 — RMI-003467 | 1021 | 81". -/
def statedTotalPages : Nat := 1021
def statedTotalDocuments : Nat := 81
/-- F17: "Complete production for Docket No. 14832-23; produced in 9 rolling productions from April 15, 2024
through July 29, 2024". -/
def statedProductions : Nat := 9

/-- Pages in a Bates range, one number per page. -/
def span (lo hi : Nat) : Nat := hi - lo + 1

/-- Pages a summary row's own Bates range covers. -/
def rangePages (r : Nat × Nat × Nat × Nat) : Nat := span r.1 r.2.1
def statedPages (r : Nat × Nat × Nat × Nat) : Nat := r.2.2.1
def statedDocuments (r : Nat × Nat × Nat × Nat) : Nat := r.2.2.2

/-- Log rows lying inside a summary row's Bates range. -/
def rowsWithin (r : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  logRows.filter fun d => r.1 ≤ d.1 && d.2.1 ≤ r.2.1

/-- Pages listed in the log, row by row. -/
def logPages : Nat := (logRows.map fun d => span d.1 d.2.1).sum
/-- Distinct values of "Date Produced". -/
def productionDates : List Nat := (logRows.map (·.2.2)).eraseDups

/-- F11 — the Production Summary's page count for "Additional Corporate & Insurance Records" is 128 where its
Bates range and the 32 log rows inside it cover 430 pages; every other category's count equals its range. The
printed totals (1,021 pages, 81 documents) add up the printed rows, and the log lists 1,343 pages in 91 rows,
produced on 13 dates where the summary says 9 productions. -/
theorem summary_understates_production :
    (summaryRows.filter (· != additionalRecords)).all (fun r => statedPages r == rangePages r) = true ∧
    statedPages additionalRecords = 128 ∧ rangePages additionalRecords = 430 ∧
    ((rowsWithin additionalRecords).map fun d => span d.1 d.2.1).sum = 430 ∧
    statedDocuments additionalRecords = 22 ∧ (rowsWithin additionalRecords).length = 32 ∧
    (summaryRows.map statedPages).sum = statedTotalPages ∧ logPages = 1343 ∧
    (summaryRows.map statedDocuments).sum = statedTotalDocuments ∧ logRows.length = 91 ∧
    statedProductions = 9 ∧ productionDates.length = 13 := by
  decide +kernel

end ProductionLog
