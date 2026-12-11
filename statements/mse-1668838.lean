import Mathlib

/-!
# f(3x) = f(x) + f(3) forces f(1) = f(3) = f(9) = f(27) = 0

The question: if `f(3x) = f(x) + f(3)`, prove `f(1) = 0`, `f(3) = 0`, `f(9) = 0` and `f(27) = 0`. Stated for `f : ℝ → ℝ` with the identity holding for every real `x`, including `x = 0` (that case is what gives `f(3) = 0`).

Source: https://math.stackexchange.com/questions/1668838
-/

namespace OMA.S_mse_1668838

theorem main : ∀ f : ℝ → ℝ, (∀ x, f (3 * x) = f x + f 3) → f 1 = 0 ∧ f 3 = 0 ∧ f 9 = 0 ∧ f 27 = 0 := by
  sorry

end OMA.S_mse_1668838
