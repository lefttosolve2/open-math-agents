import OMAStatements.S_mo_53739

-- Reduction mo-53739.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_53739_R1

open OMA.S_mo_53739

def H1 : Prop := ∀ c : ℝ, 0 < c →
    (∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => (y+c)⁻¹) (-((x+c)^2)⁻¹) x ∧
      HasDerivAt (fun y : ℝ => -((y+c)^2)⁻¹) (2*((x+c)⁻¹)^3) x)

def H2 : Prop := ∀ c : ℝ, ((0 : ℝ)+1)⁻¹ = 1

def H3 : Prop := ∀ c : ℝ, ((1 : ℝ)+1)⁻¹ = 1/2

def H4 : Prop := ∀ c : ℝ, -(((0 : ℝ)+1)^2)⁻¹ = -1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_53739.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_53739_R1
