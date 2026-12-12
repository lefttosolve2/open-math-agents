import Mathlib

/-!
# If x₁ + ⋯ + xₙ = 1, then x₁² + ⋯ + xₙ² ≥ 1/n

The question: show that if the components of a vector in `ℝⁿ` sum to `1`, the sum of their squares is at least `1/n`. By Cauchy–Schwarz, `1 = (∑ xᵢ)² ≤ n ∑ xᵢ²` (and `n ≥ 1` since the sum is `1`).

Source: https://math.stackexchange.com/questions/2094253
-/

namespace OMA.S_mse_2094253

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), ∑ i, x i = 1 → 1 / (n : ℝ) ≤ ∑ i, x i ^ 2 := by
  sorry

end OMA.S_mse_2094253
