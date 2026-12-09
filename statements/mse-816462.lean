import Mathlib

/-!
# ⁴√(161 − 72√5) = √5 − 2

The question: simplify `⁴√(161 − 72√5)`. Stated with the real fourth root written as `x ^ (1/4)`: `(161 − 72√5)^{1/4} = √5 − 2`. Indeed `(√5 − 2)² = 9 − 4√5` and `(9 − 4√5)² = 161 − 72√5`, and `√5 − 2 > 0`.

Source: https://math.stackexchange.com/questions/816462
-/

namespace OMA.S_mse_816462

theorem main : (161 - 72 * Real.sqrt 5) ^ ((1 : ℝ) / 4) = Real.sqrt 5 - 2 := by
  sorry

end OMA.S_mse_816462
