import Mathlib

/-!
# If 4x² + y² = 4x − 2y + 7 then the maximum of 5x + 6y is 16

The question asks, for real `x, y` with `4x² + y² = 4x − 2y + 7`, for the maximum value of `5x + 6y`; the answer is `16` (at `x = 14/13`, `y = 23/13`).
Formalized here as `IsGreatest` of the set of values.

Source: https://math.stackexchange.com/questions/3333007
-/

namespace OMA.S_mse_3333007

theorem main : IsGreatest {s : ℝ | ∃ x y : ℝ, 4 * x ^ 2 + y ^ 2 = 4 * x - 2 * y + 7 ∧ s = 5 * x + 6 * y} 16 := by
  sorry

end OMA.S_mse_3333007
