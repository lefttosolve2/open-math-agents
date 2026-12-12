import OMAStatements.S_mse_2317625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2317625.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have a := Real.sqrt_nonneg 2
  have b := Real.sqrt_nonneg 3
  have p : Real.sqrt 2 < 71 / 50 := by nlinarith
  have q : Real.sqrt 3 < 87 / 50 := by nlinarith
  linarith
