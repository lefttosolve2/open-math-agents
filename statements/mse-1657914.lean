import Mathlib

/-!
# If x + y + z = 1 with x, y, z > 0 then xy(x + y)² + yz(y + z)² + zx(z + x)² ≥ 4xyz

The question asks: if `x, y, z` are positive reals with `x + y + z = 1`, prove `xy(x + y)² + yz(y + z)² + zx(z + x)² ≥ 4xyz`.

Source: https://math.stackexchange.com/questions/1657914
-/

namespace OMA.S_mse_1657914

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → x * y * (x + y) ^ 2 + y * z * (y + z) ^ 2 + z * x * (z + x) ^ 2 ≥ 4 * x * y * z := by
  sorry

end OMA.S_mse_1657914
