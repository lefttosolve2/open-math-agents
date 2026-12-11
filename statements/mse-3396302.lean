import Mathlib

/-!
# If Σxᵢ = 0 and Σxᵢ² = 1 then some xᵢxⱼ ≤ −1/n

The question asks to prove: if real `x₁, …, xₙ` satisfy `Σ xᵢ = 0` and `Σ xᵢ² = 1`, then there exist `i, j` with `xᵢxⱼ ≤ −1/n`.
Formalized here for `n ≥ 1` and `x : Fin n → ℝ`.

Source: https://math.stackexchange.com/questions/3396302
-/

namespace OMA.S_mse_3396302

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n → ∑ i, x i = 0 → ∑ i, x i ^ 2 = 1 → ∃ i j, x i * x j ≤ -1 / n := by
  sorry

end OMA.S_mse_3396302
