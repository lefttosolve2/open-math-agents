import OMAStatements.S_mo_72801

-- Reduction mo-72801.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_72801_R1

open OMA.S_mo_72801

def H1 : Prop := ∀ x₁ x₂ y₁ y₂ : ℚ, x₁ ≠ x₂ → x₁ ≠ y₁ →
    (y₁-x₂)/(x₁-x₂) + (y₁-x₁)/(x₂-x₁) = 1

def H2 : Prop := ∀ x₁ x₂ y₁ y₂ : ℚ, (y₂-x₂)/(x₁-x₂) + (y₂-x₁)/(x₂-x₁) = 1

def H3 : Prop := ∀ x₁ x₂ y₁ y₂ : ℚ, (y₁-x₂)/(x₁-x₂)*(x₁-y₁) + (y₁-x₁)/(x₂-x₁)*(x₂-y₂) =
      (y₁-y₂)/(x₁-x₂)*(x₁-y₁)

def H4 : Prop := ∀ x₁ x₂ y₁ y₂ : ℚ, (y₂-x₂)/(x₁-x₂)*(x₁-y₁) + (y₂-x₁)/(x₂-x₁)*(x₂-y₂) =
      (y₁-y₂)/(x₁-x₂)*(x₂-y₂) ∧ x₁-y₁ ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_72801.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_72801_R1
