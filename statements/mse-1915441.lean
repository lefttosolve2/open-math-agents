import Mathlib

/-!
# x^4 + 131 = 3y^4 has no integer solutions

The question asks to prove that `x^4 + 131 = 3y^4` has no integer solutions.

Source: https://math.stackexchange.com/questions/1915441
-/

namespace OMA.S_mse_1915441

theorem main : ¬ ∃ x y : ℤ, x ^ 4 + 131 = 3 * y ^ 4 := by
  sorry

end OMA.S_mse_1915441
