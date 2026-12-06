import OMAStatements.S_mo_68354

-- Reduction mo-68354.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_68354_R1

open OMA.S_mo_68354

def H1 : Prop := ∀ c₁₁ c₁₂ c₂₂ : ℝ, (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 = c₁₁ ∧ a * b = c₁₂ ∧ b ^ 2 = c₂₂) ↔
    0 ≤ c₁₁

def H2 : Prop := ∀ c₁₁ c₁₂ c₂₂ : ℝ, 0 ≤ c₁₂

def H3 : Prop := ∀ c₁₁ c₁₂ c₂₂ : ℝ, 0 ≤ c₂₂

def H4 : Prop := ∀ c₁₁ c₁₂ c₂₂ : ℝ, c₁₂ ^ 2 = c₁₁ * c₂₂

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_68354.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_68354_R1
