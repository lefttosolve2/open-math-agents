import Mathlib

/-!
# x² + xy + y² = 3, y² + yz + z² = 1, x² + xz + z² = 4 with x, y, z > 0 gives xy + yz + zx = 2

The question (olympiad): for positive reals `x, y, z` with `x² + xy + y² = 3`, `y² + yz + z² = 1`, `x² + xz + z² = 4`, find `xy + yz + zx`. The answer is `2`. Writing `A, B, C` for the three left sides and `S = xy + yz + zx`, the identity `3S² = 2(AB + BC + CA) − (A² + B² + C²)` gives `3S² = 12`, and `S > 0`.

Source: https://math.stackexchange.com/questions/2643121
-/

namespace OMA.S_mse_2643121

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + x * y + y ^ 2 = 3 → y ^ 2 + y * z + z ^ 2 = 1 → x ^ 2 + x * z + z ^ 2 = 4 → x * y + y * z + z * x = 2 := by
  sorry

end OMA.S_mse_2643121
