import Mathlib

/-!
# If A.transpose = A⁻¹, distinct rows of A are orthogonal

The question: prove that if `Aᵗ = A⁻¹` then different rows of `A` are orthogonal. Stated for real `n × n` matrices with Lean’s `A⁻¹` (which is `0` for a singular `A`). If `A` is invertible, `AAᵀ = I`, whose `(i, j)` entry for `i ≠ j` is the dot product of rows `i` and `j`. If `A` is singular, `Aᵀ = 0`, so `A = 0`.

Source: https://math.stackexchange.com/questions/1812025
-/

namespace OMA.S_mse_1812025

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = A⁻¹ → ∀ i j : Fin n, i ≠ j → ∑ k, A i k * A j k = 0 := by
  sorry

end OMA.S_mse_1812025
