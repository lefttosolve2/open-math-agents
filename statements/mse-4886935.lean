import Mathlib

/-!
# (1+x^2)(1+y^2)(1+z^2) >= 64 when xy + yz + zx = 9

The question asks to prove `(1+x²)(1+y²)(1+z²) ≥ 64` for non-negative reals with `xy + yz + zx = 9`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/4886935
-/

namespace OMA.S_mse_4886935

theorem main : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x * y + y * z + z * x = 9 → 64 ≤ (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) := by
  sorry

end OMA.S_mse_4886935
