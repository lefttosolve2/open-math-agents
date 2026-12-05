import OMAStatements.S_mse_859743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_859743.main := by
  intro M hd ho
  have e : M - 1 = -(M * (M - 1).transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, ho, Matrix.mul_one]
    abel
  have h2 := congrArg Matrix.det e
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose, hd, Fintype.card_fin] at h2
  norm_num at h2
  linarith
