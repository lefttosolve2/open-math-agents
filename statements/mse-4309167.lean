import Mathlib

/-!
# If x² + y² + z² = xyz with x, y, z > 0, then xyz ≥ 27, xy + yz + zx ≥ 27, x + y + z ≥ 9

The question: `x, y, z` are positive reals with `x² + y² + z² = xyz`; prove `xyz ≥ 27`, `xy + yz + zx ≥ 27` and `x + y + z ≥ 9`. With `s = x + y + z`: `s² ≤ 3(x² + y² + z²) = 3xyz ≤ s³/9`, so `s ≥ 9`; then `xyz ≥ s²/3 ≥ 27`, and `(xy + yz + zx)² ≥ 3xyz·s ≥ 729`.

Source: https://math.stackexchange.com/questions/4309167
-/

namespace OMA.S_mse_4309167

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z → 27 ≤ x * y * z ∧ 27 ≤ x * y + y * z + z * x ∧ 9 ≤ x + y + z := by
  sorry

end OMA.S_mse_4309167
