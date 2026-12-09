import OMAStatements.S_mse_4622757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4622757.main := by
  intro n A B hA hB
  have e1 : A.transpose * B - B.transpose * A = -((A + B).transpose * (A - B)) := by
    rw [Matrix.transpose_add, add_mul, mul_sub, mul_sub, hA, hB]
    abel
  have e2 : (A.transpose * B - B.transpose * A).transpose = -(A.transpose * B - B.transpose * A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    abel
  have h1 : (A.transpose * B - B.transpose * A).det = (-1) ^ n * ((A + B).det * (A - B).det) := by
    rw [e1, Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
  have h2 : (A.transpose * B - B.transpose * A).det = (-1) ^ n * (A.transpose * B - B.transpose * A).det := by
    conv_lhs => rw [← Matrix.det_transpose, e2]
    rw [Matrix.det_neg, Fintype.card_fin]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at h1 h2 <;> linarith
