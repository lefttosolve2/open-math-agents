import OMAStatements.S_mse_2453233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2453233.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 9 / 5 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, h5]
  have e : ((1 + Real.sqrt 5) / 2) ^ 5 = (11 + 5 * Real.sqrt 5) / 2 := by
    linear_combination (Real.sqrt 5 ^ 3 + 5 * Real.sqrt 5 ^ 2 + 15 * Real.sqrt 5 + 35) / 32 * h5
  rw [e]
  linarith
