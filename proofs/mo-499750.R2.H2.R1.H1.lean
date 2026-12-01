import OMAReductions.R_mo_499750_R2_H2_R1

/-! Step H1: monotonicity of `x / (log x - 11/10)` for `x ≥ 32`, by an elementary argument:
`a (log b - log a) ≤ b - a` (from `log t ≤ t - 1`) and `log a ≥ 21/10`. -/

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hLa : (21 / 10 : ℝ) ≤ Real.log a := by
    have : Real.log 32 ≤ Real.log a := Real.log_le_log (by norm_num) ha
    linarith
  have hLab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hda : 0 < Real.log a - 11 / 10 := by linarith
  have hdb : 0 < Real.log b - 11 / 10 := by linarith
  have key : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div (ne_of_gt hb0) (ne_of_gt ha0)] at key
  have key2 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left key (le_of_lt ha0)
    have e : a * (b / a - 1) = b - a := by field_simp
    linarith
  rw [div_le_div_iff₀ hda hdb]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hLa)]
