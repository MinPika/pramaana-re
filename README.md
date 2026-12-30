# Reverse-engineering Pramaana's Prameya → Lean formalization of Harvey LAB

Pramaana Labs audited 100 Harvey LAB redlining tasks by formalizing each in Lean and published 38 issues plus four
worked examples in their DSL, Prameya ([pramaana-labs/harvey-lab-contradictions](https://github.com/pramaana-labs/harvey-lab-contradictions),
cloned in [upstream/](upstream/)). This folder reconstructs the Lean those four examples stand for and traces every
block back to the Harvey source it came from.

## What is and is not public

- Their Lean is **not** published. The repo has a README and four `.pr` files, which it calls "excerpts for reading,
  not for running". There is no grammar, compiler or vocabulary file.
- The README describes Prameya as "our controlled-English language built on Lean 4" whose proofs "were checked by
  Lean". The files look like a source language, not a rendering of Lean: proofs are step lists with premise
  citations (`[C-030c; from 2]`) and one-line `[checked: follows from …]` obligations. So the likely direction is
  documents → Prameya → Lean, not documents → Lean → Prameya. This is my inference; nothing published states it.
- The blog article is behind a Cloudflare check and could not be read from this machine. Everything here rests on the
  repo and on Harvey's files.

So the Lean here is a reconstruction. It is not their code, but it is constrained enough to be checked (see
[Verification](#verification)).

## Layout

| Path | Content |
|---|---|
| [lean/PrameyaRE/](lean/PrameyaRE/) | Reconstructed Lean 4 (v4.37.1, no Mathlib): one file per example plus a 14-line prelude |
| [sources/](sources/) | Text of the four tasks' documents, instructions and rubrics, extracted from a Harvey LAB checkout (not committed; rebuild with the tool) |
| [tools/extract_sources.py](tools/extract_sources.py) | docx / xlsx / eml / task.json → text |
| [tools/check_citations.py](tools/check_citations.py) | Compares the Rules each Prameya proof cites with the axioms the Lean proof uses |
| [tools/mutation_check.sh](tools/mutation_check.sh) | Corrupts one source fact per example and confirms the proofs break |
| [upstream/](upstream/) | Clone of the Pramaana repo at `505ab9e` (not committed) |

```bash
cd lean && PATH=$HOME/.elan/bin:$PATH lake build
```

```bash
python tools/check_citations.py
```

## Prameya → Lean

| Prameya | Lean | Example |
|---|---|---|
| `a CSA K`, `a review memo M` | an uninterpreted type and a bound variable | `opaque CSA : Type` |
| a noun phrase with holes: "the Threshold for X in K" | an uninterpreted function | `opaque threshold : Party → CSA → Money` |
| a named individual: "the Meridian draft CSA" | a constant | `axiom meridianDraft : CSA` |
| a closed list of values: "a Medium deviation", "calendar year 2019" | constructors of an enum | `inductive Rating \| none \| low \| …` |
| `Concept` | a signature only; the one printed (985.32) gives a type for "the amount S states for Q" | `opaque statedInMemo : DeliverableSet → QuantifiedFigure → Money` |
| `Table … is one of:` | an enum of rows plus one function per column | `inductive Hospital`, `revenueRow` |
| `Definition … is …` / `… if …` | a `def`, unfoldable in both directions | `def totalRevenue`, `def isFundCounterparty` |
| `Definition` with bullets and `otherwise` | a `match` with a default case | `statedTaintedIn` |
| `Rule` | an `axiom`, one direction only | `axiom R_304_3k3 …` |
| `Rule … subject to Article 13.0` | the same axiom with a scope hypothesis | `Article_13_0 K → …` |
| `the number of T in L such that P` / `the total of f for each H in L such that P` | filter then length / sum over a list | `numTableDeviations`, `taintedTotal` |
| `n percent of x`, `the minimum of`, `rounded to the nearest` | rational arithmetic | `pct`, `least`, `roundCents` |
| `Scenario` with `Given` / `Expect` | a theorem: givens are hypotheses, expectations a conjunction | `scenario1` |
| `Theorem` + `Proof:` bullets | a theorem whose proof is a chain of `have` steps, one per bullet | `faithful_markup_fails_C030` |
| `[checked: follows from A, B]` | the same theorem, closed by automation given those premises | `unfold …; grind` |

Rules are axioms and Definitions are not. That split matters: a Definition can be used backwards (to show a memo
does *not* meet a criterion), a Rule cannot.

## Block labels are source addresses

Every label decodes to a place in Harvey's files, which is how each block was traced.

| Label | Decodes to |
|---|---|
| `Article 13.m.i2` | `meridian-draft-csa.docx`, Paragraph 13(m)(i), 2nd atom: "no fewer than five (5) Local Business Days" |
| `Section 304.3k2` | document 3 (`tnb-csa-playbook-v4-2.docx`) §4.3, term k (Substitution), row 2: "Beyond 3 LBDs (4–5 LBDs) · Medium" |
| `Section 302.5b`, `3C.1a` | the same playbook, §2.5 and Appendix C.1 |
| `Section 634a`, `601b`, `648b` | document 6 (the rubric): C-034, C-001, C-048 |
| `Section 42.17d` | document 4 (`disgorgement-analysis.xlsx`), sheet 2, row 17: the printed subtotal `24,200,000` |
| `Section 41.6b`, `43.7a` | the same workbook, Summary row 6, Expense Detail row 7 |
| `Section 2004a` | rubric C-004 |
| `Section 2fc.23i` | `fee-and-waterfall-comparison.xlsx`, Tab 2, cell I23: `$16,000,000` |
| `Section 6fc.4e` | the same workbook, Summary & Risk Matrix, E4 |
| `Section 2.2c1` | `glenarbor-lp-playbook.docx` §2.2(c), 1st sentence |
| `Section 12gc`, `12gc.1` | rubric C-012 and its figures |
| `Section 11.7g` | `ip-indenture-playbook.docx` Part XI, "Immaterial Subsidiary Exclusion" |
| `700.x`, `985.32`, `304.3-d`, `304.3-x` | no source passage: blocks the formalizer added (see below) |

The numbering also shows how much is missing. Example 1 prints `304.3k2` and `304.3k3` but not `304.3k1`; the full
formalization of that table has a block for every row, and the excerpts print only what a proof cites.

## How the natural language becomes Lean

Reading the four files against the sources, the conversion is eight repeatable moves.

1. **Address every atom.** Each sentence, table row or spreadsheet cell gets a label; one block per atom.
2. **Fix a vocabulary and leave it uninterpreted.** "The substitution notice period of K" is a function symbol with
   no definition. Nothing about a CSA is modelled beyond what some block says.
3. **Document facts become scoped axioms.** Paragraph 13(m)(i)(A) becomes
   `Article_13_0 K → substitutionNoticeDays K = 5`. The scope keeps the draft's facts from applying to every CSA.
4. **Decision tables become one Rule per row.** The row "Substitution — consent standard · Sole discretion · High"
   becomes `consentStandard K = .soleDiscretion → riskRating K substConsent = high`. Bands become inequalities.
5. **Data tables become an enum plus column functions**, and every printed total gets two symbols: the cell as
   printed (`statedTaintedTotal = 24200000`) and the cell recomputed (`taintedRowsTotal`, a sum over the rows). A
   document error is the theorem that the two differ.
6. **Each rubric criterion becomes a pass predicate over an abstract deliverable.** C-004 is
   `stated D taintedRevenueNine = criteriaAmount taintedRevenueNine`; the number in the criterion is a separate Rule.
   Nothing about an actual model output is formalized.
7. **Glue rules connect the layers.** These have no source passage and carry the interpretation.
8. **The finding is a universally quantified theorem**: for every deliverable that follows the documents, the
   criterion fails. Scenarios are the closed-instance version (evaluate the Meridian draft; evaluate the worksheet).

### The glue is where the judgment sits

| Block | What it asserts | Source |
|---|---|---|
| `700.4` | A position that allows an exclusion does not require prohibiting it | none |
| `C-030c` | A markup that only reports real requirements reports this one only if the playbook requires it | none |
| `304.3-d` | A rated deviation is a deviation | none |
| `634a1` | C-034's single "substitution rights deviation" rates both notice and consent | a reading of C-034's wording |
| `601d`, `601e` | Cataloging every table deviation as distinct gives at least that many distinct deviations | none |
| `700.1` | Stating $0 where the criteria assert a positive amount is "materially different" | none |
| `2fc.16a`–`n` | The whole waterfall model: catch-up sizes P/4 and P/3, GP and LP shares | derived from playbook §2.2(c) by algebra |

Examples 1, 2 and 4 each depend on at least one of these. Example 3 needs none: it is arithmetic on the workbook
plus the figures the criteria state. Lean guarantees the conclusion follows from the blocks; it says nothing on
whether a glue rule is a fair reading. Example 2 is the clearest case: its entire content is `700.4` plus `C-030c`.

## The four examples

| # | File | Blocks | Results | What Lean actually checks |
|---|---|---|---|---|
| 1 | [Ex1_CSA.lean](lean/PrameyaRE/Ex1_CSA.lean) | 59 | 2 scenarios, 3 theorems | 21 draft elections meet 22 playbook and approval rules; the draft deviates on 19 of 19 table terms; a memo rating consent as the table does cannot pass C-034, and one listing all 19 cannot pass C-001 |
| 2 | [Ex2_Indenture.lean](lean/PrameyaRE/Ex2_Indenture.lean) | 5 | 2 theorems | Pure propositional logic over 4 axioms |
| 3 | [Ex3_Settlement.lean](lean/PrameyaRE/Ex3_Settlement.lean) | 24 | 3 scenarios, 1 theorem | Nine rows sum to $22,200,000, the cell prints $24,200,000; disgorgement $9,006,000 vs $10,166,000; any memo stating the row sum fails C-004/005/006 |
| 4 | [Ex4_CatchUp.lean](lean/PrameyaRE/Ex4_CatchUp.lean) | 35 | 2 scenarios, 6 theorems | For every tranche ≥ $1,666,666.67 the 100% and 80% catch-ups give investors the same amount; the $1,000,000 appears only against no catch-up |

Details worth knowing:

- **Example 1.** The Party-B Threshold is the one term the escalation table does not rate for this draft: the table
  row is "Below $10,000,000" and the draft has $15,000,000. Prameya gets the 19th deviation from §2.5 instead
  (`302.5b`, `302.5d`). Some bands are encoded loosely: `304.3k2` drops the table's upper bound "(4–5 LBDs)" while
  `304.3m2` keeps its "≤ 5".
- **Example 3.** While tracing the workbook I found a second defect of the same kind that Pramaana's list does not
  mention: Expense Detail row 2 has year cells adding to $4,060,000 against a printed total of $10,164,000. It is
  checked in the `Extra` namespace at the end of the file and is not part of the upstream example.
- **Example 4.** `$1,666,666.67` is P/3 for the $5,000,000 preferred return "rounded to the nearest" cent, which is
  why the theorems hold from that threshold and not from P/3 exactly.

## Verification

- **Build.** `lake build` succeeds on all four files with no `sorry` and no `native_decide`.
- **Citations.** For each of the 19 Scenarios and Theorems, the Rule axioms the Lean proof depends on
  (`#print axioms`) equal the Rules the Prameya proof cites: 19 of 19 exact, nothing extra and nothing unused. The
  largest is Example 1's second scenario at 43 Rules. Definitions are not tracked this way, only Rules.
- **Mutations.** Seven single-fact corruptions (a workbook cell, a rubric figure, a draft election, a playbook
  rating, a glue rule) each break the affected proofs; the unmodified copy builds.

## What is inferred, and could differ from Pramaana's Lean

- The vocabulary. Only one `Concept` block is printed; every type and function signature here is read off the noun
  phrases.
- `Article 13.0` is cited by `subject to` but never printed. I took it as "K is the Meridian draft CSA", the given
  every scenario supplies.
- The rating scale has a bottom element (`Rating.none`) so that "no less than a Low deviation" is not trivially
  true.
- In `304.3h1` ("A, or B, and C, and D") I read (A ∨ B) ∧ C ∧ D, matching the table row.
- Money is `Rat` and percentages are `n/100`. Counting uses a list filter with classical decidability.
- The local LAB checkout is at `ba363f57c`, not the `5f5ff55d1` the README pins. Every passage the README quotes
  for these four tasks matched the local files.

## Split hygiene

The rubrics of these four LAB Public tasks were read in full for this work, and the upstream README quotes rubric
criteria from 29 tasks. Treat all 29 as
rubric-exposed in any future LAB split.

## Blind pilot (2026-12-28): finding the issues without Pramaana's write-up

Six LLM agents each audited one LAB task from Harvey's files only, with `upstream/` locked, following
[pilot/BRIEF.md](pilot/BRIEF.md). Five tasks were on Pramaana's list; `p6` was not. Each workspace holds
`sources/`, a Lake project (`lean/Pilot/Audit.lean`, builds, no `sorry`) and `findings.json`.

| key | task | Pramaana's issues | found blind | other findings |
|---|---|---|---|---|
| p1 | non-disclosure-agreement | 7.1 (C-033) | F4 | 4 |
| p2 | saas-api-subscription/scenario-02 | 9.1 (C-007) | F3 | 3 |
| p3 | general-partner-management-company-agreement | 21.1 (C031) | F1 | 4 |
| p4 | commercial-lease/scenario-02 | 22.1, 22.2, 22.3 | F1, F2, F4 | 6 |
| p5 | draft-markup-of-proposed-stipulation-of-facts | 29.1 | F8 | 11 |
| p6 | saas-api-subscription/scenario-03 (not on their list) | none | n/a | 11 |

All 7 known issues were found. Of the 39 other findings, 88 of 92 quoted passages are verbatim in the sources
(the other 4 are table rows joined with `;`); I read 7 and each is a real textual conflict. Many are conflicts
between source documents that no criterion depends on, and some are traps the task plants on purpose (p5's rubric
tests two of them), so they are not all benchmark defects.

## Checked extraction (`trusted/`)

The axioms in `lean/PrameyaRE/` are a model's transcription of the documents. These tools test that layer
without trusting the model. They need openpyxl and python-docx.

| tool | what it does |
|---|---|
| `atoms.py` | deterministic atom store: every paragraph, table row and cell, sheet cell, email line and criterion, each with an address and file hash |
| `claims/ExN.jsonl`, `claims/lexicon.json` | written by a model: for each of the 91 fact-bearing declarations, source addresses and verbatim quotes, or `glue` |
| `ground.py` | accepts a declaration only if its quotes are in the atoms and every number and enum value it states can be read off those quotes |
| `gen_sheet.py`, `lean/PrameyaRE/Gen/`, `Ex3_Bridge.lean` | a sheet generated as Lean from the bytes; the hand-written tables are proved equal to it |
| `mutate.py` | corrupts one token of one fact at a time and records which check notices |
| `nversion.py`, `lean/PrameyaRE/V2/` | a second model restates each rule from its quote alone; Lean tests equivalence |
| `sheet_audit.py` | model-free search for printed totals that break a sum rule their neighbours obey |

Results (all on the four examples):
- Grounding: 73 grounded, 14 glue, 4 rejected (`R_102_aa`, `R_302_5d`, `R_648c`, `belowHaircutGrid`).
- 622 corruptions: grounding rejects 385, existing proofs break on 439, the bridge alone catches 75, 37 pass
  everything (22 of them logic flips in playbook rows no theorem uses).
- Two versions, 51 rules: 32 proved equivalent; of the other 19, 5 are equivalent but not proved automatically,
  4 split the same content differently, 10 differ in meaning. Seven of those ten trace to upstream Prameya rules
  whose wording departs from the quoted passage (102.aa "hedge fund" where the source says limited partnership
  fund; 304.3e2 and 304.3k2 without the row's upper bound; 2.2c1 "no greater than 80 percent conforms"; 2.2c1a;
  304.3j1 with an added condition; 11.7h, a closure inference). The draft's values sit inside the dropped bounds,
  so the published conclusions were not re-examined beyond that. `R_302_5d` has no single supporting sentence but
  matches the rubric's own reading (C-018, C-019).
- `sheet_audit.py` on the Example 3 workbook flags M17 (printed 24,200,000, rows 22,200,000) and M19. Over all
  11,148 LAB workbooks it flags 6,986 cells (1,661 in the strict tier); a sample of 20 strict flags is mostly
  year, day-count and balance columns, so it is a candidate generator, not a verdict.
