import Mathlib

/-!
# Every square matrix is a symmetric matrix plus a skew-symmetric matrix

The question: show that every square matrix `A` can be written as `S + K` with `S` symmetric and `K` skew-symmetric. Stated for real `n × n` matrices. Take `S = (A + Aᵀ)/2` and `K = (A − Aᵀ)/2`.

Source: https://math.stackexchange.com/questions/875873
-/

namespace OMA.S_mse_875873

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), ∃ S K : Matrix (Fin n) (Fin n) ℝ, S.transpose = S ∧ K.transpose = -K ∧ A = S + K := by
  sorry

end OMA.S_mse_875873
