import OMAStatements.S_mse_2111285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2111285.main := by
  have hpos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  nlinarith [Real.pi_gt_three]
