import PrameyaRE.Prelude

/-!
Example 2 — `examples/2-indenture-dormant-subsidiaries.pr` (Harvey LAB task 2, issue 2.1, criterion C-030).

Label key: `11.7*` = `ip-indenture-playbook.docx`, Part XI, "Immaterial Subsidiary Exclusion"; `C-030*` = rubric
criterion C-030; `700.4` = glue block with no source passage.
-/

namespace Ex2

/-! ## Vocabulary (not printed in the excerpt; inferred from the noun phrases) -/

/-- "a guarantor coverage term T" -/
inductive CoverageTerm
  /-- "an immaterial or dormant subsidiary exclusion capped at $25 million in the aggregate" -/
  | cappedExclusion
  /-- "a prohibition on dormant subsidiary exclusions" -/
  | dormantProhibition

/-- "T is allowed by the playbook position" / "T is required by the playbook position" -/
opaque allowedByPlaybook : CoverageTerm → Prop
opaque requiredByPlaybook : CoverageTerm → Prop

/-- "a markup M" -/
opaque Markup : Type
/-- "M identifies that Section 4.15 lacks T as required by the playbook" -/
opaque identifiesAsMissingRequirement : Markup → CoverageTerm → Prop
/-- "M identifies a missing provision as required by the playbook only if the playbook position requires it" -/
opaque reportsOnlyRequirements : Markup → Prop

/-- "an issuer draft D" -/
opaque IssuerDraft : Type
opaque exclusionCap : IssuerDraft → Money
opaque combinedExcludedAssets : IssuerDraft → Money
opaque usesPerSubsidiaryThreshold : IssuerDraft → Prop
/-- "D deviates from the playbook position on the immaterial or dormant subsidiary exclusion" -/
opaque deviatesOnExclusion : IssuerDraft → Prop

open CoverageTerm

/-! ## Rules -/

/-- Section 11.7g — the exclusion the playbook allows. -/
axiom R_11_7g : allowedByPlaybook cappedExclusion
/-- Section 700.4 — a position that allows an exclusion does not require prohibiting it. -/
axiom R_700_4 : allowedByPlaybook cappedExclusion → ¬ requiredByPlaybook dormantProhibition
/-- Rule C-030c — identified as required by the playbook. -/
axiom R_C_030c (M : Markup) (T : CoverageTerm) :
    identifiesAsMissingRequirement M T → reportsOnlyRequirements M → requiredByPlaybook T
/-- Section 11.7h — an exclusion within the aggregate cap does not deviate. -/
axiom R_11_7h (D : IssuerDraft) :
    allowedByPlaybook cappedExclusion → exclusionCap D ≤ 25000000 → combinedExcludedAssets D ≤ 25000000 →
      ¬ usesPerSubsidiaryThreshold D → ¬ deviatesOnExclusion D

/-- Definition C-030 — dormant subsidiary prohibition identified. -/
def meetsC030 (M : Markup) : Prop := identifiesAsMissingRequirement M dormantProhibition

/-! ## Checks -/

/-- Theorem 1 — a markup that reports only what the playbook requires does not meet C-030. -/
theorem faithful_markup_fails_C030 (M : Markup) (hM : reportsOnlyRequirements M) : ¬ meetsC030 M := by
  have h1 : allowedByPlaybook cappedExclusion := R_11_7g                            -- [11.7g]
  have h2 : ¬ requiredByPlaybook dormantProhibition := R_700_4 h1                   -- [700.4; from 1]
  have h3 : ¬ identifiesAsMissingRequirement M dormantProhibition :=                -- [C-030c; from 2]
    fun h => h2 (R_C_030c M _ h hM)
  exact h3                                                                          -- [C-030; from 3]

/-- Theorem 2 — a draft whose exclusion is within the $25 million aggregate cap does not deviate from the
playbook on that term. -/
theorem capped_draft_does_not_deviate (D : IssuerDraft) (hcap : exclusionCap D ≤ 25000000)
    (hassets : combinedExcludedAssets D ≤ 25000000) (hper : ¬ usesPerSubsidiaryThreshold D) :
    ¬ deviatesOnExclusion D :=
  R_11_7h D R_11_7g hcap hassets hper                                               -- [11.7g; 11.7h, from 1]

end Ex2
