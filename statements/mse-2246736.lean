import Mathlib

/-!
# The point of x² + y² + z² = 19 maximizing 2x + 3y + 5z

The question: which point of the sphere `x² + y² + z² = 19` maximizes `2x + 3y + 5z`? Answer: the unique maximizer is `(√2, 3√2/2, 5√2/2)`, with maximum value `19√2`. Formalized as: the point lies on the sphere, the value there bounds the value at every point of the sphere, and any point of the sphere attaining it is that point.

Source: https://math.stackexchange.com/questions/2246736
-/

namespace OMA.S_mse_2246736

theorem main : (Real.sqrt 2) ^ 2 + (3 * Real.sqrt 2 / 2) ^ 2 + (5 * Real.sqrt 2 / 2) ^ 2 = 19 ∧ (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 19 → 2 * x + 3 * y + 5 * z ≤ 2 * Real.sqrt 2 + 3 * (3 * Real.sqrt 2 / 2) + 5 * (5 * Real.sqrt 2 / 2)) ∧ (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 19 → 2 * x + 3 * y + 5 * z = 2 * Real.sqrt 2 + 3 * (3 * Real.sqrt 2 / 2) + 5 * (5 * Real.sqrt 2 / 2) → x = Real.sqrt 2 ∧ y = 3 * Real.sqrt 2 / 2 ∧ z = 5 * Real.sqrt 2 / 2) := by
  sorry

end OMA.S_mse_2246736
