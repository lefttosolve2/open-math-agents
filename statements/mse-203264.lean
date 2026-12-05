import Mathlib

/-!
# x³ + 1 = 15x has three solutions in [−4, 4]

The question: show that the equation `x³ + 1 = 15x` has three solutions in the interval `[−4, 4]`. Formalized as three distinct solutions `x₁ < x₂ < x₃` in `[−4, 4]`; the proof applies the intermediate value theorem to `x³ − 15x + 1` on `[−4, 0]`, `[0, 1]` and `[1, 4]`.

Source: https://math.stackexchange.com/questions/203264
-/

namespace OMA.S_mse_203264

theorem main : ∃ x₁ x₂ x₃ : ℝ, -4 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ ≤ 4 ∧ x₁ ^ 3 + 1 = 15 * x₁ ∧ x₂ ^ 3 + 1 = 15 * x₂ ∧ x₃ ^ 3 + 1 = 15 * x₃ := by
  sorry

end OMA.S_mse_203264
