import Mathlib

/-!
# Σ (3x+1)/(x+1) ≤ 9/2 when x + y + z = 1

The question asks to prove, for `x, y, z > 0` with `x + y + z = 1`, that `(3x+1)/(x+1) + (3y+1)/(y+1) + (3z+1)/(z+1) ≤ 9/2`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/3717128
-/

namespace OMA.S_mse_3717128

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → (3 * x + 1) / (x + 1) + (3 * y + 1) / (y + 1) + (3 * z + 1) / (z + 1) ≤ 9 / 2 := by
  sorry

end OMA.S_mse_3717128
