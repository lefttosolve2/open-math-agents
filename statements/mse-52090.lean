import Mathlib

/-!
# The only solution of 4√(x − 3) − √(6x − 17) = 3 is x = 7

The question: solve `4√(x − 3) − √(6x − 17) = 3`. Stated for real `x ≥ 3`, where both square roots are real: the equation holds if and only if `x = 7`. With `u = √(x − 3)`, the equation reads `√(6u² + 1) = 4u − 3`; squaring gives `5u² − 12u + 4 = 0`, so `u = 2` or `u = 2/5`, and `u = 2/5` makes `4u − 3` negative.

Source: https://math.stackexchange.com/questions/52090
-/

namespace OMA.S_mse_52090

theorem main : ∀ x : ℝ, 3 ≤ x → (4 * Real.sqrt (x - 3) - Real.sqrt (6 * x - 17) = 3 ↔ x = 7) := by
  sorry

end OMA.S_mse_52090
