import OMAStatements.S_mse_140337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_140337.main := by
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have h63 : Real.log 7 + Real.log 9 = Real.log 63 := by
    rw [← Real.log_mul (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (9 : ℝ) ≠ 0)]
    norm_num
  have h64 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlt : Real.log 63 < Real.log 64 := Real.log_lt_log (by norm_num) (by norm_num)
  unfold Real.logb
  rw [div_lt_div_iff₀ h8 h7]
  nlinarith [sq_nonneg (Real.log 7 - Real.log 9),
    mul_pos (show (0 : ℝ) < 2 * Real.log 8 - (Real.log 7 + Real.log 9) by linarith)
      (show (0 : ℝ) < 2 * Real.log 8 + (Real.log 7 + Real.log 9) by linarith)]
