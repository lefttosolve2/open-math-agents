import OMAStatements.S_mse_4684977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4684977.main := by
  intro A hA
  have hs : ∀ i j, A j i = A i j := fun i j => by
    rw [← Matrix.transpose_apply A i j, hA]
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Fintype.card_fin, Nat.cast_ofNat]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 0 3), sq_nonneg (A 1 2),
    sq_nonneg (A 1 3), sq_nonneg (A 2 3), sq_nonneg (A 0 0 + 1 / 2), sq_nonneg (A 1 1 + 1 / 2),
    sq_nonneg (A 2 2 + 1 / 2), sq_nonneg (A 3 3 + 1 / 2)]
