import OMAStatements.S_mse_1805790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1805790.main := by
  intro n A B hn hA hB
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have hdA : A.det * A.det = 1 := by
    have := congrArg Matrix.det hA
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdB : B.det * B.det = 1 := by
    have := congrArg Matrix.det hB
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have e1 : A + B = A * (A + B).transpose * B := by
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, hA', Matrix.one_mul, Matrix.mul_assoc,
      hB, Matrix.mul_one, add_comm]
  have e2 : A - B = -(A * (A - B).transpose * B) := by
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, hA', Matrix.one_mul, Matrix.mul_assoc,
      hB, Matrix.mul_one, neg_sub]
  have d1 : (A + B).det = A.det * B.det * (A + B).det := by
    conv_lhs => rw [e1]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have d2 : (A - B).det = -(A.det * B.det * (A - B).det) := by
    conv_lhs => rw [e2]
    rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin,
      hn.neg_one_pow]
    ring
  by_cases hs : A.det * B.det = 1
  · right
    rw [hs] at d2
    linarith
  · left
    have hs2 : A.det * B.det = -1 := by
      have hm : (A.det * B.det - 1) * (A.det * B.det + 1) = 0 := by
        linear_combination (B.det * B.det) * hdA + hdB
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd (by linarith) hs
      · linarith
    rw [hs2] at d1
    linarith
