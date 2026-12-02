import OMAStatements.S_mse_3349201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3349201.main := by
  have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h26 : (7 : ℝ) / 2 < Real.sqrt 26 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith
