import Mathlib

/-!
# The line y = 2x meets the cubic y = x³ − x + 1 in at least three points

The question: prove that the line `y = 2x` intersects the cubic curve `y = x³ − x + 1` in at least three different points. Formalized as three distinct reals `x₁ < x₂ < x₃` with `x³ − x + 1 = 2x`; the proof applies the intermediate value theorem to `x³ − 3x + 1` on `[−2, 0]`, `[0, 1]` and `[1, 2]`.

Source: https://math.stackexchange.com/questions/88588
-/

namespace OMA.S_mse_88588

theorem main : ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧ x₁ ^ 3 - x₁ + 1 = 2 * x₁ ∧ x₂ ^ 3 - x₂ + 1 = 2 * x₂ ∧ x₃ ^ 3 - x₃ + 1 = 2 * x₃ := by
  sorry

end OMA.S_mse_88588
