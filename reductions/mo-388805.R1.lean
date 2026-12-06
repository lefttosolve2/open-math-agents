import OMAStatements.S_mo_388805

-- Reduction mo-388805.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_388805_R1

open OMA.S_mo_388805

def H1 : Prop := box.Nonempty

def H2 : Prop := IsCompact box

def H3 : Prop := (∀ x:E, energy x≠⊤ ↔ x∈box)

def H4 : Prop := LowerSemicontinuous energy ∧ Convex ℝ {p:E×ℝ|energy p.1≤(p.2:WithTop ℝ)} ∧ (∀ x:E, SubdifferentiableAt x ↔ x∈box ∧ EventuallyZero x) ∧ box ⊆ closure {x:E|SubdifferentiableAt x} ∧ IsProbabilityMeasure boxLaw ∧ boxLaw box=1 ∧ (∀ U:Set E, IsOpen U → (U∩box).Nonempty → 0<boxLaw U) ∧ boxLaw {x:E|SubdifferentiableAt x}=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_388805.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_388805_R1
