import Mathlib

/-!
# If x + y + z = 3 with x, y, z > 0 then x² + y² + z² ≥ 3xyz

The question asks: given `x + y + z = 3` with `x`, `y`, `z` positive numbers, prove that `x² + y² + z² ≥ 3xyz`.
Formalized here for positive reals.

Source: https://math.stackexchange.com/questions/1179131
-/

namespace OMA.S_mse_1179131

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 3 → x ^ 2 + y ^ 2 + z ^ 2 ≥ 3 * x * y * z := by
  sorry

end OMA.S_mse_1179131
