import Mathlib

/-!
# If every row of an invertible matrix sums to 1, so does every row of its inverse

The question: if every row of a matrix `A` sums to `1`, why do the rows of `A⁻¹` sum to `1` too, and is it true for every such matrix? Stated for every invertible real `n × n` matrix (invertible: `det A` is a unit). The row condition says `A·𝟙 = 𝟙` for the all-ones vector `𝟙`, so `A⁻¹·𝟙 = A⁻¹·A·𝟙 = 𝟙`.

Source: https://math.stackexchange.com/questions/2619258
-/

namespace OMA.S_mse_2619258

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → (∀ i, ∑ j, A i j = 1) → ∀ i, ∑ j, A⁻¹ i j = 1 := by
  sorry

end OMA.S_mse_2619258
