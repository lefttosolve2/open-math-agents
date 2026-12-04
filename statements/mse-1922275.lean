import Mathlib

/-!
# 15x^2 - 7y^2 = 16 has no integer solutions

The question asks to show that the equation `15x^2 - 7y^2 = 16` has no integer solutions.

Source: https://math.stackexchange.com/questions/1922275
-/

namespace OMA.S_mse_1922275

theorem main : ¬ ∃ x y : ℤ, 15 * x ^ 2 - 7 * y ^ 2 = 16 := by
  sorry

end OMA.S_mse_1922275
