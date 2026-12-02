import Mathlib
/-! # Problem on differential inclusion
https://mathoverflow.net/questions/218345 -/
namespace OMA.S_mo_218345
open Set
theorem main : ∀ (a b : ℝ), a < b → ∀ (x : ℝ → ℝ), Differentiable ℝ x →
    (∀ t, deriv x t ∈ ({a,b} : Set ℝ)) →
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ y : ℝ, F y ∈ ({a,b} : Set ℝ)) ∧
      ∀ t, deriv x t = F (x t) := by sorry
end OMA.S_mo_218345
