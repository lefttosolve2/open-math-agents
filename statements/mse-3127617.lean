import Mathlib

/-!
# If x²(y − z) + y²(z − x) + z²(x − y) = 0 then two of x, y, z are equal

The question asks to prove that if `x`, `y`, `z` are real numbers with `x²(y − z) + y²(z − x) + z²(x − y) = 0`, then at least two of them are equal.

Source: https://math.stackexchange.com/questions/3127617
-/

namespace OMA.S_mse_3127617

theorem main : ∀ x y z : ℝ, x ^ 2 * (y - z) + y ^ 2 * (z - x) + z ^ 2 * (x - y) = 0 → x = y ∨ y = z ∨ z = x := by
  sorry

end OMA.S_mse_3127617
