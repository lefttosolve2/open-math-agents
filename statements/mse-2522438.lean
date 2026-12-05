import Mathlib

/-!
# x^2 - 7y^2 = -1 has no integer solutions

The question asks to show that the equation `x^2 - 7y^2 = -1` has no solutions in integers `x, y`. The proof reduces modulo 7, as the hint suggests.

Source: https://math.stackexchange.com/questions/2522438
-/

namespace OMA.S_mse_2522438

theorem main : ∀ x y : ℤ, x ^ 2 - 7 * y ^ 2 ≠ -1 := by
  sorry

end OMA.S_mse_2522438
