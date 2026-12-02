import Mathlib

/-!
# a√(1-b²) + b√(1-a²) ≤ 1

The question asks to prove `a√(1-b²) + b√(1-a²) ≤ 1`.
Formalized here for real `a, b` in `[-1, 1]`.

Source: https://math.stackexchange.com/questions/375260
-/

namespace OMA.S_mse_375260

theorem main : ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → a * Real.sqrt (1 - b ^ 2) + b * Real.sqrt (1 - a ^ 2) ≤ 1 := by
  sorry

end OMA.S_mse_375260
