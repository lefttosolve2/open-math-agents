import Mathlib
/-! # Milnor’s smoothed corners and boundary defining functions
https://mathoverflow.net/questions/466014
-/
namespace OMA.S_mo_466014
open scoped ContDiff
def chart (a b : ℝ) : ℝ × ℝ := (2*a*b, a^2-b^2)
theorem main :
    (¬ ∃ F : ℝ × ℝ → ℝ, DifferentiableAt ℝ F 0 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ a b : ℝ, 0 ≤ a → a < ε → 0 ≤ b → b < ε →
        F (chart a b) = a*b / Real.sqrt (a^2+b^2)) ∧
    (∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ p, fderiv ℝ G p ≠ 0) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → G (chart a b) = 2*a*b ∧
        (G (chart a b) = 0 ↔ a = 0 ∨ b = 0) ∧ (0 < G (chart a b) ↔ 0 < a ∧ 0 < b)) := by sorry
end OMA.S_mo_466014
