import PrameyaRE.Ex2_Indenture

/-! Second, independent statement of the Example 2 rules, written from the quoted passages alone. -/

namespace V2.Ex2
open _root_.Ex2 _root_.Ex2.CoverageTerm

axiom R_11_7g : allowedByPlaybook cappedExclusion

/-- A cap above $25 million, excluded subsidiaries above $25 million combined, or a per-subsidiary threshold
is off the playbook position. -/
axiom R_11_7h (D : IssuerDraft) :
    exclusionCap D > 25000000 ∨ combinedExcludedAssets D > 25000000 ∨ usesPerSubsidiaryThreshold D →
    deviatesOnExclusion D

end V2.Ex2
