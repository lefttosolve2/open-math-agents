import OMAStatements.S_mo_335325

-- Reduction mo-335325.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_335325_R1

open OMA.S_mo_335325

def H1 : Prop := ∀ (Ω : Set Space), SmoothBoundedDomain Ω →
    ∀ (q : ℝ), 0 < q → ∀ z : Space, z ∉ closure Ω →
      (∃ ν : SignedMeasure Space, IsBalayage Ω q z ν)

def H2 : Prop := ∀ (Ω : Set Space), (∃ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c)

def H3 : Prop := ∀ (Ω : Set Space), ∀ (ν : SignedMeasure Space), IsBalayage Ω q z ν →
        ∀ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c →
          0 ≤ ν

def H4 : Prop := ∀ (Ω : Set Space), (ν.totalVariation Set.univ).toReal = q * c⁻¹ * ∫ y, ‖z - y‖⁻¹ ∂ω

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_335325.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_335325_R1
