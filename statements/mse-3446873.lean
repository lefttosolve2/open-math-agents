import Mathlib

/-!
# √(2a²+b+1) + √(2b²+a+1) ≥ 4 when a + b = 2

The question asks: let `a, b` be non-negative numbers with `a + b = 2`. Prove `√(2a^2 + b + 1) + √(2b^2 + a + 1) ≥ 4`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/3446873
-/

namespace OMA.S_mse_3446873

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 2 → Real.sqrt (2 * a ^ 2 + b + 1) + Real.sqrt (2 * b ^ 2 + a + 1) ≥ 4 := by
  sorry

end OMA.S_mse_3446873
