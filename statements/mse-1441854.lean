import Mathlib

/-!
# x² - 6x - 7 ≥ 0 exactly when x ≥ 7 or x ≤ -1

The question: why is the solution set of `x² - 6x - 7 ≥ 0` given by `x ≥ 7` or `x ≤ -1`? Stated for real `x` as an equivalence.

Source: https://math.stackexchange.com/questions/1441854
-/

namespace OMA.S_mse_1441854

theorem main : ∀ x : ℝ, x ^ 2 - 6 * x - 7 ≥ 0 ↔ x ≥ 7 ∨ x ≤ -1 := by
  sorry

end OMA.S_mse_1441854
