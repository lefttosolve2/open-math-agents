import Mathlib

/-!
# Integer solutions of y − x = √(y + x)

The question: find the integer solutions of `y − x = √(y + x)`. The hypothesis `x + y ≥ 0` is added so that the square root is defined. Answer: exactly `x = (t² − t)/2`, `y = (t² + t)/2` for an integer `t ≥ 0` (stated as `2x = t² − t`, `2y = t² + t`).

Source: https://math.stackexchange.com/questions/1607146
-/

namespace OMA.S_mse_1607146

theorem main : ∀ x y : ℤ, 0 ≤ x + y → ((y : ℝ) - x = Real.sqrt (y + x) ↔ ∃ t : ℤ, 0 ≤ t ∧ 2 * x = t ^ 2 - t ∧ 2 * y = t ^ 2 + t) := by
  sorry

end OMA.S_mse_1607146
