import Mathlib

/-!
# x^2 = 7 + 13y^2 has no integer solutions

The question asks to show that `x^2 = 7 + 13y^2` has no integer solutions. Modulo `13` it would make `7` a square, and it is not.

Source: https://math.stackexchange.com/questions/2979428
-/

namespace OMA.S_mse_2979428

theorem main : ¬ ∃ x y : ℤ, x ^ 2 = 7 + 13 * y ^ 2 := by
  sorry

end OMA.S_mse_2979428
