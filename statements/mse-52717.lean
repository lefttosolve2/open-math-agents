import Mathlib

/-!
# Orthogonal columns do not force orthogonal rows, but orthonormal columns do

The question: if the columns of a square real matrix are pairwise orthogonal, are its rows pairwise orthogonal too? Stated in two parts: no in general, since `[[1, 2], [1, −2]]` has orthogonal columns `(1, 1)`, `(2, −2)` but rows `(1, 2)`, `(1, −2)` with dot product `−3`; and yes when the columns are orthonormal, since `AᵀA = I` implies `AAᵀ = I` for square matrices. Pairwise orthogonality of the columns is read as: the off-diagonal entries of `AᵀA` vanish (and of `AAᵀ` for the rows).

Source: https://math.stackexchange.com/questions/52717
-/

namespace OMA.S_mse_52717

theorem main : (∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, i ≠ j → (A.transpose * A) i j = 0) ∧ ¬ ∀ i j, i ≠ j → (A * A.transpose) i j = 0) ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose * A = 1 → A * A.transpose = 1 := by
  sorry

end OMA.S_mse_52717
