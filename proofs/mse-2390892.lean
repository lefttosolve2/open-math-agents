import OMAStatements.S_mse_2390892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2390892.main := by
  have hp : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  rw [Real.logb, Real.logb, one_div_div, one_div_div, ← add_div, lt_div_iff₀ hp]
  have hsq : Real.pi ^ 2 < 2 * 5 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have h := Real.log_lt_log (by positivity) hsq
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
  push_cast at h
  linarith
