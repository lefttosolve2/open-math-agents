import Mathlib

/-!
# Largest leading coefficient of a quartic with 0 ≤ P ≤ 1 on [−1, 1] is 4

The question: let `P(x) = Ax⁴ + Bx³ + Cx² + Dx + E`. Find the largest value of `A` such that `0 ≤ P(x) ≤ 1` for all `x ∈ [−1, 1]`. Answer: `A = 4` (attained by `P(x) = 4x⁴ − 4x² + 1`).

Source: https://math.stackexchange.com/questions/1527309
-/

namespace OMA.S_mse_1527309

theorem main : (∀ A B C D E : ℝ, (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ A * x ^ 4 + B * x ^ 3 + C * x ^ 2 + D * x + E ∧ A * x ^ 4 + B * x ^ 3 + C * x ^ 2 + D * x + E ≤ 1) → A ≤ 4) ∧ ∃ B C D E : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 4 * x ^ 4 + B * x ^ 3 + C * x ^ 2 + D * x + E ∧ 4 * x ^ 4 + B * x ^ 3 + C * x ^ 2 + D * x + E ≤ 1 := by
  sorry

end OMA.S_mse_1527309
