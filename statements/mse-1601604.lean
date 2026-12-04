import Mathlib

/-!
# (x-y)^3 + (y-z)^3 + (z-x)^3 > 0 for x < y < z

The question asks to prove `(x-y)^3 + (y-z)^3 + (z-x)^3 > 0` for real numbers `x < y < z`.
Formalized exactly so.

Source: https://math.stackexchange.com/questions/1601604
-/

namespace OMA.S_mse_1601604

theorem main : ∀ x y z : ℝ, x < y → y < z → 0 < (x - y) ^ 3 + (y - z) ^ 3 + (z - x) ^ 3 := by
  sorry

end OMA.S_mse_1601604
