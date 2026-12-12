import Mathlib

/-!
# x²yz + y²zx + z²xy ≤ 1/3 when x² + y² + z² = 1

The question asks for a proof that `x²yz + y²zx + z²xy ≤ 1/3` for `x, y, z > 0` with `x² + y² + z² = 1`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/1136019
-/

namespace OMA.S_mse_1136019

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + y ^ 2 + z ^ 2 = 1 → x ^ 2 * y * z + y ^ 2 * z * x + z ^ 2 * x * y ≤ 1 / 3 := by
  sorry

end OMA.S_mse_1136019
