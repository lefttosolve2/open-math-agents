import Mathlib

/-!
# For triangle sides x, y, z: x² + y² + z² < 2(xy + yz + xz)

The question asks: if `x`, `y`, `z` are the side lengths of a triangle, prove that `x² + y² + z² < 2(xy + yz + xz)`.
Formalized here for positive reals satisfying the three strict triangle inequalities.

Source: https://math.stackexchange.com/questions/1804220
-/

namespace OMA.S_mse_1804220

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x < y + z → y < x + z → z < x + y → x ^ 2 + y ^ 2 + z ^ 2 < 2 * (x * y + y * z + x * z) := by
  sorry

end OMA.S_mse_1804220
