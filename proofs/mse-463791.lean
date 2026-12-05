import OMAStatements.S_mse_463791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_463791.main := by
  intro n A B C D h1 h2 h3
  rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h1 h2
  have hM : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks D.transpose (-B.transpose) (-C.transpose) A.transpose = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have e0 : A * D.transpose + B * -C.transpose = 1 := by
      rw [mul_neg, ← h3]
      abel
    have e1 : A * -B.transpose + B * A.transpose = 0 := by
      rw [mul_neg, ← h1]
      abel
    have e2 : C * D.transpose + D * -C.transpose = 0 := by
      rw [mul_neg, ← h2]
      abel
    have e3 : C * -B.transpose + D * A.transpose = 1 := by
      have h4 := congrArg Matrix.transpose h3
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.transpose_one] at h4
      rw [mul_neg, ← h4]
      abel
    rw [e0, e1, e2, e3]
  have hN : Matrix.fromBlocks D.transpose (-B.transpose) (-C.transpose) A.transpose *
      Matrix.fromBlocks A B C D = 1 := by
    rw [← Matrix.inv_eq_right_inv hM]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hM)
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hN
  have h5 := (Matrix.fromBlocks_inj.mp hN).2.2.2
  rw [← h5, neg_mul]
  abel
