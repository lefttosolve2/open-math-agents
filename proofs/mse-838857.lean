import OMAStatements.S_mse_838857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_838857.main := by
  intro x
  have h4 : (4 : ℝ) ^ x = (2 : ℝ) ^ x * (2 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h6 : (6 : ℝ) ^ x = (2 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h9 : (9 : ℝ) ^ x = (3 : ℝ) ^ x * (3 : ℝ) ^ x := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h4, h6, h9]
  nlinarith [sq_nonneg ((2 : ℝ) ^ x - (3 : ℝ) ^ x), sq_nonneg ((2 : ℝ) ^ x - 1), sq_nonneg ((3 : ℝ) ^ x - 1)]
