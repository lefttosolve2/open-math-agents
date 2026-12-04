import Mathlib

/-!
# x^5 + y^5 = 2x^2y^2 over ℚ makes 1 - xy a square

The question asks to prove that if `x, y` are rational and `x^5 + y^5 = 2x^2y^2`, then `1 - xy` is a perfect square.
Formalized here as: `1 - xy` is the square of a rational number.

Source: https://math.stackexchange.com/questions/141475
-/

namespace OMA.S_mse_141475

theorem main : ∀ x y : ℚ, x ^ 5 + y ^ 5 = 2 * x ^ 2 * y ^ 2 → ∃ q : ℚ, 1 - x * y = q ^ 2 := by
  sorry

end OMA.S_mse_141475
