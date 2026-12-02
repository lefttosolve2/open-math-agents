import OMAStatements.S_mse_1304373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1304373.main := by
  intro n A h
  have h2 : A.det ^ 2 = 1 := by rw [← Matrix.det_pow, h, Matrix.det_one]
  have h3 : (A.det - 1) * (A.det + 1) = 0 := by nlinarith [h2]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · left; linarith
  · right; linarith
