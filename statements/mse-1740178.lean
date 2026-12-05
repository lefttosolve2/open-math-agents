import Mathlib

/-!
# 3x^2 - 7y^2 = 1 has no integer solutions

The question asks to show that `3x^2 - 7y^2 = 1` has no solution in integers `x, y`.

Source: https://math.stackexchange.com/questions/1740178
-/

namespace OMA.S_mse_1740178

theorem main : ¬ ∃ x y : ℤ, 3 * x ^ 2 - 7 * y ^ 2 = 1 := by
  sorry

end OMA.S_mse_1740178
