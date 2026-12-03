import Mathlib

/-!
# x^2 + y^2 + z^2 + 3(x+y+z) + 5 = 0 has no integer solutions

The question asks how to prove that `x^2 + y^2 + z^2 + 3(x+y+z) + 5 = 0` has no integer solutions.
Formalized here: for all integers `x, y, z` the left side is nonzero.

Source: https://math.stackexchange.com/questions/582501
-/

namespace OMA.S_mse_582501

theorem main : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 3 * (x + y + z) + 5 ≠ 0 := by
  sorry

end OMA.S_mse_582501
