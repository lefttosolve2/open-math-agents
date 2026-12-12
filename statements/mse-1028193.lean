import Mathlib

/-!
# 2x = 2y implies x = y for integers

The question asks how to show `2x = 2y ⇒ x = y` for integers `x, y`.
Formalized here: `∀ x y : ℤ, 2 * x = 2 * y → x = y`.

Source: https://math.stackexchange.com/questions/1028193
-/

namespace OMA.S_mse_1028193

theorem main : ∀ x y : ℤ, 2 * x = 2 * y → x = y := by
  sorry

end OMA.S_mse_1028193
