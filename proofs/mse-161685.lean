import OMAStatements.S_mse_161685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_161685.main := by
  have L : Real.log (3 / 4) = Real.log 3 - Real.log 4 := Real.log_div (by norm_num) (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hL : Real.log 3 - Real.log 4 ≠ 0 := (sub_neg.mpr h34).ne
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Real.logb
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_sub, L]
  have e : Real.log 4 * (1 / ((Real.log 3 - Real.log 4) / Real.log 4)) - Real.log 3 * (1 / ((Real.log 3 - Real.log 4) / Real.log 3)) = -Real.log 12 := by
    rw [show (12 : ℝ) = 3 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    field_simp
    ring
  rw [e, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num
