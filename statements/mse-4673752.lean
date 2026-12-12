import Mathlib

/-!
# If a² + b² = c² + d² = 1 and ac + bd = 0, then a² + c² = b² + d² = 1 and ab + cd = 0

The question: let `a² + b² = 1`, `c² + d² = 1` and `ac + bd = 0`; prove `a² + c² = 1`, `b² + d² = 1` and `ab + cd = 0`. Real numbers. The hypotheses say `M Mᵀ = I` for `M = [[a, b], [c, d]]`; a one-sided inverse of a square matrix is two-sided, so `Mᵀ M = I`, which is the conclusion.

Source: https://math.stackexchange.com/questions/4673752
-/

namespace OMA.S_mse_4673752

theorem main : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → a * c + b * d = 0 → a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 := by
  sorry

end OMA.S_mse_4673752
