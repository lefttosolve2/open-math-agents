import Mathlib

/-!
# Minimum of (2x + 3y)(8/x + 3/y) for positive x, y

The question asks for the minimum value of `(2x + 3y)(8/x + 3/y)` when `x` and `y` are positive.
Formalized here: the expression is at least `49` for positive real `x, y` (equality at `x = 2y`).

Source: https://math.stackexchange.com/questions/2509102
-/

namespace OMA.S_mse_2509102

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → 49 ≤ (2 * x + 3 * y) * (8 / x + 3 / y) := by
  sorry

end OMA.S_mse_2509102
