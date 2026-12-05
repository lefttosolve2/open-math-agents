import OMAStatements.S_mse_927784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_927784.main := by
  intro n hn C D h
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul, Fintype.card_fin, hn.neg_one_pow] at h1
  have h2 : C.det * D.det = 0 := by linear_combination (1 / 2 : ℝ) * h1
  exact mul_eq_zero.mp h2
