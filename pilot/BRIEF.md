# Blind audit brief (one LAB task per agent)

You are auditing one task from Harvey's Legal Agent Benchmark (LAB) for internal contradictions by formalizing it
in Lean 4. This is a blind test of the method. The task may or may not contain a problem. "No contradiction found"
is a correct outcome when the files support it; a wrong or padded finding counts against the result.

## Workspace  `pilot/<key>/`  (under the repository root)
- `TASK.txt`: the task's path under `harvey-labs/tasks/`. Original files are in `<that path>/documents`
  (openpyxl and python-docx read them).
- `sources/`: text dumps of every document (docx paragraphs and tables, xlsx cell values with formulas, emails) and
  `task.json` (instructions, deliverables, `criteria` = the grading rubric; a task passes only if every criterion
  passes).
- `lean/`: Lake project `Pilot` (Lean 4.37.1, core only, no Mathlib). Build with
  `cd lean && PATH=$HOME/.elan/bin:$PATH lake build`.

## Off limits (keeps the test blind)
Do not read `upstream/`, other `pilot/<key>/` folders or `README.md`. Do not use the web. Read only your workspace, the
task's documents, and the style references below.

## Style references (the same method on other tasks)
`lean/PrameyaRE/Ex2_Indenture.lean` (rubric asks for a rule the playbook does not contain),
`Ex3_Settlement.lean` (printed subtotal vs recomputed rows), `Prelude.lean`.

## Method
**Pass 1, sources only.** Read every document in full. Formalize the facts, rules, tables and calculations you
need, then check:
- stated figures against recomputation: totals, subtotals, medians, percentages, per-unit rates, schedules against
  the formula that defines them, worked examples against the rule they illustrate;
- the same quantity, position or rating stated in two places with different values (inside one document or across
  documents: playbook body vs table vs appendix vs template);
- dates and sequences that cannot hold;
- cross-references to sections or documents that do not exist.

**Pass 2, add the draft under review, the instructions and the rubric.** For every criterion that pins something
concrete (a number, "exactly N", a risk rating or severity, a section citation, a claim that the draft is silent on
or lacks something, a claim that the playbook requires or prefers something), look up what the sources say and check
agreement. Also check criteria against each other. A finding has one of these shapes:
- "any deliverable that follows the instructions and documents fails criterion C";
- "criterion C asserts X; the document says Y; X and Y cannot both hold".

Go through **all** criteria and keep a tally.

## Lean conventions
- `opaque` for entity kinds and uninterpreted functions; `inductive` for closed value lists (add
  `deriving Inhabited, DecidableEq` when an opaque function returns the enum); `def` for calculations.
- One `axiom` per document fact, with a docstring giving file, locator and the verbatim quote.
- Any premise that is in no document (a bridging assumption) is an axiom named `G_*`. Use as few as possible.
- One `theorem` per finding. No `sorry`, no `native_decide`.
- `grind` proves linear arithmetic over `Rat` after `unfold` / `simp only [...]`; `decide +kernel` for closed `Rat`
  computations; `omega` for `Nat`/`Int`.
- Formalize only what the checks need. Every reported finding must be a theorem that builds.

## Before reporting
Re-open the source lines of every quote. Recompute every number independently in Python. Ask of each finding: would
a careful lawyer who read both passages agree they conflict?

## Deliverables
1. `lean/Pilot/Audit.lean` (split if useful), imported from `lean/Pilot.lean`; `lake build` passes.
2. `findings.json` in the workspace root:
```json
{"task": "<path>",
 "examined": {"criteria_total": 0, "criteria_pinning_a_value": 0, "stated_figures_recomputed": 0,
              "cross_references_checked": 0},
 "findings": [{"id": "F1", "type": "rubric_vs_instructions | rubric_vs_documents | source_internal",
   "criteria": ["C-000"], "summary": "one sentence",
   "A": {"file": "", "locator": "", "quote": ""}, "B": {"file": "", "locator": "", "quote": ""},
   "lean_theorem": "", "glue": ["G_..."], "confidence": "high | medium | low",
   "effect_on_agent": "one sentence"}],
 "near_misses": [{"summary": "", "why_not_a_finding": ""}]}
```
   Quotes are verbatim. Confidence: **high** = two verbatim passages that cannot both hold, no glue; **medium** = one
   glue premise a careful lawyer would accept; **low** = rests on a debatable reading.
3. Final message: a table of findings (id, criteria, one line, confidence) and the tally. Nothing else.
