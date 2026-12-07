import Mathlib

/-!
# 2x⁴ − 9x² + 4 = 0 has a solution in (0, 1)

The question: show that the equation `2x⁴ − 9x² + 4 = 0` has at least one solution in `(0, 1)`. As a quadratic in `x²` its roots are `x² = 4` and `x² = 1/2`, so `x = √2/2` is a solution, and `0 < √2/2 < 1`.

Source: https://math.stackexchange.com/questions/2848208
-/

namespace OMA.S_mse_2848208

theorem main : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 2 * x ^ 4 - 9 * x ^ 2 + 4 = 0 := by
  sorry

end OMA.S_mse_2848208
