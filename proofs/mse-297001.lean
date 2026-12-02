import OMAStatements.S_mse_297001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_297001.main := by
  intro n hn
  have h : (4 : ℝ) ^ (Real.logb 2 n) = (2 : ℝ) ^ (Real.logb 2 n) * (2 : ℝ) ^ (Real.logb 2 n) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  rw [h, Real.rpow_logb (by norm_num) (by norm_num) hn]
  ring
