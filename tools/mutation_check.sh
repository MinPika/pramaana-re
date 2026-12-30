#!/usr/bin/env bash
# Corrupt one source fact per example in a scratch copy and confirm the affected proofs stop checking.
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/../lean"
S=$(mktemp -d); trap 'rm -rf "$S"' EXIT
mut() { # description, file, sed expression
  rm -rf "$S/w"; mkdir -p "$S/w"; cp -r lakefile.toml lean-toolchain PrameyaRE.lean PrameyaRE "$S/w/"
  sed -i "$3" "$S/w/PrameyaRE/$2"
  cmp -s "PrameyaRE/$2" "$S/w/PrameyaRE/$2" && { echo "NOT APPLIED  $1"; return; }
  n=$( (cd "$S/w" && lake build 2>&1) | grep -c "^error: PrameyaRE/$2")
  [ "$n" -gt 0 ] && echo "BREAKS ($n)   $1" || echo "STILL PASSES $1"
}
mut "Ex3: nine rows made to add to the printed 24.2M" Ex3_Settlement.lean 's/| BR001 => (580000,/| BR001 => (2580000,/'
mut "Ex3: C-004 corrected to 22.2M" Ex3_Settlement.lean 's/criteriaAmount taintedRevenueNine = 24200000 ∧/criteriaAmount taintedRevenueNine = 22200000 ∧/'
mut "Ex1: draft notice period 5 -> 3 LBD" Ex1_CSA.lean 's/Article_13_0 K → substitutionNoticeDays K = 5/Article_13_0 K → substitutionNoticeDays K = 3/'
mut "Ex1: playbook rates sole discretion Medium" Ex1_CSA.lean 's/consentStandard K = .soleDiscretion → riskRating K substConsent = high/consentStandard K = .soleDiscretion → riskRating K substConsent = medium/'
mut "Ex4: Tab 2 implied total 25M -> 24M" Ex4_CatchUp.lean 's/def tab2ImpliedTotal : Money := 25000000/def tab2ImpliedTotal : Money := 24000000/'
mut "Ex4: C-012 asserts 0" Ex4_CatchUp.lean 's/def lpDisadvantageC012 : Money := 1000000/def lpDisadvantageC012 : Money := 0/'
mut "Ex2: 700.4 without its negation" Ex2_Indenture.lean 's/allowedByPlaybook cappedExclusion → ¬ requiredByPlaybook dormantProhibition/allowedByPlaybook cappedExclusion → requiredByPlaybook dormantProhibition/'
