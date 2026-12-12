import OMAStatements.S_mse_3153833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3153833.main := by
  intro A h
  have h1 : A ^ 4 = -1 := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_pow, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at h2
  nlinarith [sq_nonneg (A.det ^ 2)]
