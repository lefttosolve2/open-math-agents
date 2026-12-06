import OMAStatements.S_mo_293326

-- Reduction mo-293326.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_293326_R1

open OMA.S_mo_293326

def H1 : Prop := (¬ HoldsInCohomology.{0} TorsionDivisible TorsionDivisible)

def H2 : Prop := HoldsInCohomology.{u} TorsionDivisible (IsSubgroupOf TorsionDivisible)

def H3 : Prop := HoldsInCohomology.{u} TorsionDivisible (IsSubquotientOf TorsionDivisible)

def H4 : Prop := (¬ HoldsInCohomology.{0} FinitelyGenerated FinitelyGenerated) ∧ (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubgroupOf FinitelyGenerated)) ∧ (¬ HoldsInCohomology.{0} FinitelyGenerated (IsSubquotientOf FinitelyGenerated))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293326.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_293326_R1
