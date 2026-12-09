import Mathlib

/-!
# xᵢ ≥ 0, Σ xᵢ ≤ 1/2 ⟹ ∏ (1 − xᵢ) ≥ 1/2

The question asks how to show that `x₁, …, xₙ ≥ 0` and `x₁ + ⋯ + xₙ ≤ 1/2` imply `(1 − x₁)(1 − x₂)⋯(1 − xₙ) ≥ 1/2`.
Formalized here with the numbers given as a function `x : Fin n → ℝ`.

Source: https://math.stackexchange.com/questions/216721
-/

namespace OMA.S_mse_216721

theorem main : ∀ n : ℕ, ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i ≤ 1 / 2 → ∏ i, (1 - x i) ≥ 1 / 2 := by
  sorry

end OMA.S_mse_216721
