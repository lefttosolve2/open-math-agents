import OMAStatements.S_mse_1994320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1994320.main := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hb : 5 * Real.log 3 < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  show Real.log 3 / Real.log 2 < Real.log 6 / Real.log 3
  rw [h6]
  have hd : (Real.log 2 + Real.log 3) / Real.log 3 - Real.log 3 / Real.log 2 = (Real.log 2 * (Real.log 2 + Real.log 3) - Real.log 3 ^ 2) / (Real.log 2 * Real.log 3) := by
    field_simp
  have hn : 0 < Real.log 2 * (Real.log 2 + Real.log 3) - Real.log 3 ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hlt), sq_nonneg (8 * Real.log 2 - 5 * Real.log 3), sq_nonneg (Real.log 3 - Real.log 2)]
  have hq := div_pos hn (mul_pos h2 h3)
  linarith
