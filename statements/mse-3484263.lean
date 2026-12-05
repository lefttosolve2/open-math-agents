import Mathlib

/-!
# max of 2(x+y+z) − xy − yz − zx on x² + y² + z² = 3, x, y, z ≥ 0, is 7/2

The question: let `x, y, z ≥ 0` with `x² + y² + z² = 3`; find the maximum of `C = 2(x + y + z) − xy − yz − xz`. Answer: the maximum is `7/2` (attained at `x = 1 + √2/2`, `y = 1 − √2/2`, `z = 0`).

Source: https://math.stackexchange.com/questions/3484263
-/

namespace OMA.S_mse_3484263

theorem main : (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ^ 2 + y ^ 2 + z ^ 2 = 3 → 2 * (x + y + z) - x * y - y * z - x * z ≤ 7 / 2) ∧ ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 ∧ 2 * (x + y + z) - x * y - y * z - x * z = 7 / 2 := by
  sorry

end OMA.S_mse_3484263
