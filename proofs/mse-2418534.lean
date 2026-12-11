import OMAStatements.S_mse_2418534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2418534.main := by
  intro m n p A B C h
  have h0 : A * A.transpose * (B - C) = 0 := by rw [Matrix.mul_sub, h, sub_self]
  have hMM : (A.transpose * (B - C)).transpose * (A.transpose * (B - C)) = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, h0, Matrix.mul_zero]
  have hM0 : A.transpose * (B - C) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hMM
  rw [← sub_eq_zero, ← Matrix.mul_sub]
  exact hM0
