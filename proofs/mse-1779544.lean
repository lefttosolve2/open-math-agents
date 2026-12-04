import OMAStatements.S_mse_1779544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1779544.main := by
  have hπ := Real.pi_gt_d2
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith)
  have e : Real.log 2 + Real.log 3 + Real.log 5 = Real.log 30 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have e2 : Real.log (Real.pi ^ 3) = 3 * Real.log Real.pi := by rw [Real.log_pow]; norm_num
  have h30 : (30 : ℝ) < Real.pi ^ 3 := by
    have := pow_lt_pow_left₀ hπ (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have hl : Real.log 30 < Real.log (Real.pi ^ 3) := Real.log_lt_log (by norm_num) h30
  unfold Real.logb
  rw [one_div_div, one_div_div, one_div_div, ← add_div, ← add_div, div_lt_iff₀ hlogπ, e]
  linarith
