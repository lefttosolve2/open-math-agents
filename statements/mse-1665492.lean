import Mathlib

/-!
# If x² = y + z, y² = x + z, z² = x + y, then 1/(x+1) + 1/(y+1) + 1/(z+1) = 1

The question: if `x² = y + z`, `y² = x + z` and `z² = x + y`, prove `1/(x+1) + 1/(y+1) + 1/(z+1) = 1`. Stated for real `x, y, z` with the added hypothesis `x + y + z ≠ 0`: at `x = y = z = 0` the three equations hold and the sum is `3`. With `s = x + y + z`, `x(x + 1) = s`, so `x + 1 ≠ 0` and `1/(x + 1) = x/s`; likewise for `y`, `z`; the sum is `s/s = 1`.

Source: https://math.stackexchange.com/questions/1665492
-/

namespace OMA.S_mse_1665492

theorem main : ∀ x y z : ℝ, x ^ 2 = y + z → y ^ 2 = x + z → z ^ 2 = x + y → x + y + z ≠ 0 → 1 / (x + 1) + 1 / (y + 1) + 1 / (z + 1) = 1 := by
  sorry

end OMA.S_mse_1665492
