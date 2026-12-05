import Mathlib

/-!
# If every row of an invertible matrix sums to k ≠ 0, every row of its inverse sums to 1/k

The question: let `A` be a nonsingular `n × n` matrix whose rows all sum to `k ≠ 0`; show that the rows of `A⁻¹` all sum to `1/k`. Stated for real matrices, nonsingular as `det A` a unit. With `𝟙` the all-ones vector, `A𝟙 = k𝟙`, so `𝟙 = A⁻¹A𝟙 = k·A⁻¹𝟙`.

Source: https://math.stackexchange.com/questions/946776
-/

namespace OMA.S_mse_946776

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : ℝ), IsUnit A.det → k ≠ 0 → (∀ i, ∑ j, A i j = k) → ∀ i, ∑ j, A⁻¹ i j = 1 / k := by
  sorry

end OMA.S_mse_946776
