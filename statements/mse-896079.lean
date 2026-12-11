import Mathlib

/-!
# ax − 2by + cz = 0 and ac − b² > 0 ⟹ zx − y² ≤ 0

The question asks: for real numbers `a, b, c, x, y, z` with `ax − 2by + cz = 0` and `ac − b² > 0`, prove `zx − y² ≤ 0`.

Source: https://math.stackexchange.com/questions/896079
-/

namespace OMA.S_mse_896079

theorem main : ∀ a b c x y z : ℝ, a * x - 2 * b * y + c * z = 0 → a * c - b ^ 2 > 0 → z * x - y ^ 2 ≤ 0 := by
  sorry

end OMA.S_mse_896079
