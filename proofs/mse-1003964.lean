import OMAStatements.S_mse_1003964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1003964.main := by
  have h10 : (√10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs : (3 : ℝ) < √10 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e1 : 14 + 4 * √10 = (√10 + 2) ^ 2 := by nlinarith
  have e2 : 14 - 4 * √10 = (√10 - 2) ^ 2 := by nlinarith
  rw [e1, e2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  ring
