import Mathlib

/-!
# 1/(3x²+1) + 1/(3y²+1) + 1/(3z²+1) ≥ 3/16 for x, y, z ≥ 1 with sum 6

The question: for reals `x, y, z ≥ 1` with `x + y + z = 6`, prove `1/(3x²+1) + 1/(3y²+1) + 1/(3z²+1) ≥ 3/16`.

Source: https://math.stackexchange.com/questions/2646467
-/

namespace OMA.S_mse_2646467

theorem main : ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x + y + z = 6 → 3 / 16 ≤ 1 / (3 * x ^ 2 + 1) + 1 / (3 * y ^ 2 + 1) + 1 / (3 * z ^ 2 + 1) := by
  sorry

end OMA.S_mse_2646467
