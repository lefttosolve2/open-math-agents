import OMAStatements.S_mse_3743888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3743888.main := by
  intro n A B hA hB hs
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have key : A * (A.transpose + B.transpose) * B = A + B := by
    rw [mul_add, add_mul, hA', one_mul, Matrix.mul_assoc, hB, mul_one, add_comm]
  have hdA : A.det * A.det = 1 := by
    have h := congrArg Matrix.det hA
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h1 : (A + B).det = A.det * (A + B).det * B.det := by
    conv_lhs => rw [← key]
    rw [Matrix.det_mul, Matrix.det_mul, ← Matrix.transpose_add, Matrix.det_transpose]
  have hB' : B.det = -A.det := by linarith
  rw [hB'] at h1
  linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * (A + B).det * hdA
