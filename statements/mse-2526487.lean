import Mathlib

/-!
# No real a₁, …, a₁₆ have ∑ aᵢ² = 2017 and ∑ aᵢ = 1009

The question: prove there is no real solution `(a₁, …, a₁₆)` of `a₁² + ⋯ + a₁₆² = 2017`, `a₁ + ⋯ + a₁₆ = 1009`. By Cauchy–Schwarz, `(∑ aᵢ)² ≤ 16 ∑ aᵢ²`, but `1009² = 1018081 > 16·2017 = 32272`.

Source: https://math.stackexchange.com/questions/2526487
-/

namespace OMA.S_mse_2526487

theorem main : ¬ ∃ a : Fin 16 → ℝ, ∑ i, a i ^ 2 = 2017 ∧ ∑ i, a i = 1009 := by
  sorry

end OMA.S_mse_2526487
