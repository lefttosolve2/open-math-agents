import Mathlib

/-!
# Maximum of x⁷ + y⁷ + z⁷ given x + y + z = 0 and x² + y² + z² = 1

The question: find the maximum of `x⁷ + y⁷ + z⁷` over real `x, y, z` with `x + y + z = 0` and `x² + y² + z² = 1`. Answer: `7√6/72`, attained at `x = y = -√6/6`, `z = √6/3`.

Source: https://math.stackexchange.com/questions/391454
-/

namespace OMA.S_mse_391454

theorem main : IsGreatest {v : ℝ | ∃ x y z : ℝ, x + y + z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ v = x ^ 7 + y ^ 7 + z ^ 7} (7 * Real.sqrt 6 / 72) := by
  sorry

end OMA.S_mse_391454
