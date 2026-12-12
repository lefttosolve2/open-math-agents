import Mathlib

/-!
# x^3 + y^3 = 400 and x^2 y + x y^2 = 200 give x + y = 10

The question gives `x^3 + y^3 = 400` and `x^2 y + x y^2 = 200` and asks for `x + y`.
Formalized here for real `x, y`: `x + y = 10`.

Source: https://math.stackexchange.com/questions/1491733
-/

namespace OMA.S_mse_1491733

theorem main : ∀ x y : ℝ, x ^ 3 + y ^ 3 = 400 → x ^ 2 * y + x * y ^ 2 = 200 → x + y = 10 := by
  sorry

end OMA.S_mse_1491733
