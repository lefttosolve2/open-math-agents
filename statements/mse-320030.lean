import Mathlib

/-!
# x²(z-y) + y²(x-z) + z²(y-x) = 0 forces two of x, y, z to be equal

The question asks to show that `x, y, z` are not distinct if `x²(z-y) + y²(x-z) + z²(y-x) = 0`.
Formalized here: for real numbers, two of them are equal.

Source: https://math.stackexchange.com/questions/320030
-/

namespace OMA.S_mse_320030

theorem main : ∀ x y z : ℝ, x ^ 2 * (z - y) + y ^ 2 * (x - z) + z ^ 2 * (y - x) = 0 → x = y ∨ y = z ∨ z = x := by
  sorry

end OMA.S_mse_320030
