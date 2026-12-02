import OMAStatements.S_mse_1790343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1790343.main := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have e1 : 4 + 2 * Real.sqrt 3 = (Real.sqrt 3 + 1) ^ 2 := by linear_combination (-1) * hs
  have e2 : 4 - 2 * Real.sqrt 3 = (Real.sqrt 3 - 1) ^ 2 := by linear_combination (-1) * hs
  rw [e1, e2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  rw [show Real.sqrt 3 + 1 - (Real.sqrt 3 - 1) = (2 : ℝ) by ring]
