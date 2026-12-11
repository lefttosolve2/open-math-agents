import Mathlib

/-!
# If x + 2y = 8 then the minimum of x + y + 3/x + 9/(2y) is 8

The question asks, for positive reals `x, y` with `x + 2y = 8`, for the minimum of `x + y + 3/x + 9/(2y)`; the answer is `8` (at `x = 2`, `y = 3`).
Formalized here as `IsLeast` of the set of values.

Source: https://math.stackexchange.com/questions/4024960
-/

namespace OMA.S_mse_4024960

theorem main : IsLeast {v : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + 2 * y = 8 ∧ v = x + y + 3 / x + 9 / (2 * y)} 8 := by
  sorry

end OMA.S_mse_4024960
