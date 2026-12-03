import Mathlib

/-!
# x^2 + y^2 + z^2 = 2(x + z - 1) forces x^3 + y^3 + z^3 = 2

The question asks to show that if `x^2 + y^2 + z^2 = 2(x + z - 1)` then `x^3 + y^3 + z^3` is constant, and to find the value.
Formalized here: for real `x, y, z` satisfying the equation, `x^3 + y^3 + z^3 = 2`.

Source: https://math.stackexchange.com/questions/1402427
-/

namespace OMA.S_mse_1402427

theorem main : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 2 * (x + z - 1) → x ^ 3 + y ^ 3 + z ^ 3 = 2 := by
  sorry

end OMA.S_mse_1402427
