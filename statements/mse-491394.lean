import Mathlib

/-!
# min of √(a²+64) + √(b²+1) with ab = 8 is 5√5

The question: let `a, b` be positive numbers with `ab = 8`; find the minimum of `√(a² + 64) + √(b² + 1)`. Answer: `5√5`, attained at `a = 4`, `b = 2`.

Source: https://math.stackexchange.com/questions/491394
-/

namespace OMA.S_mse_491394

theorem main : (∀ a b : ℝ, 0 < a → 0 < b → a * b = 8 → 5 * Real.sqrt 5 ≤ Real.sqrt (a ^ 2 + 64) + Real.sqrt (b ^ 2 + 1)) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = 8 ∧ Real.sqrt (a ^ 2 + 64) + Real.sqrt (b ^ 2 + 1) = 5 * Real.sqrt 5 := by
  sorry

end OMA.S_mse_491394
