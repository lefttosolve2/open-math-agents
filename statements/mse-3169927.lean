import Mathlib

/-!
# If a^{2x−1} = b^{1−3y} and a^{3x−1} = b^{2y−2}, then 13xy = 7x + 5y − 3

The question: if `a^{2x−1} = b^{1−3y}` and `a^{3x−1} = b^{2y−2}`, show `13xy = 7x + 5y − 3`. Added hypotheses: `a > 0`, `a ≠ 1`, `b > 0`, with real exponents (for `a = 1` the claim fails, e.g. `b = 1`). Taking logarithms, `(2x − 1) ln a = (1 − 3y) ln b` and `(3x − 1) ln a = (2y − 2) ln b`; eliminating `ln b` gives `ln a · ((2x − 1)(2y − 2) − (3x − 1)(1 − 3y)) = 0`, and `ln a ≠ 0`.

Source: https://math.stackexchange.com/questions/3169927
-/

namespace OMA.S_mse_3169927

theorem main : ∀ a b x y : ℝ, 0 < a → a ≠ 1 → 0 < b → a ^ (2 * x - 1) = b ^ (1 - 3 * y) → a ^ (3 * x - 1) = b ^ (2 * y - 2) → 13 * x * y = 7 * x + 5 * y - 3 := by
  sorry

end OMA.S_mse_3169927
