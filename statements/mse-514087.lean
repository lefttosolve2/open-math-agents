import Mathlib

/-!
# 2x² - x = 2y² - y forces x = y over the integers

The question asks for a proof that if `2x^2 - x = 2y^2 - y` for integers `x, y`, then `x = y`.
Formalized here: for all integers `x, y`, `2 * x ^ 2 - x = 2 * y ^ 2 - y` implies `x = y`.

Source: https://math.stackexchange.com/questions/514087
-/

namespace OMA.S_mse_514087

theorem main : ∀ x y : ℤ, 2 * x ^ 2 - x = 2 * y ^ 2 - y → x = y := by
  sorry

end OMA.S_mse_514087
