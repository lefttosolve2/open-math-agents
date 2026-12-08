import OMAStatements.S_mse_1766582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1766582.main := by
  have hu : Filter.Tendsto (fun x : ℝ => -x + -1) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_neg_atBot_atTop
  have hl : Filter.Tendsto (fun x : ℝ => -1 - 1 / (-x + -1)) Filter.atBot (nhds (-1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hu)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_le_atBot (-2)] with x hx
    have hu1 : (1 : ℝ) ≤ -x + -1 := by linarith
    have hu0 : (0 : ℝ) < -x + -1 := by linarith
    have hv : (-x + -1) * (1 / (-x + -1)) = 1 := mul_one_div_cancel hu0.ne'
    have hv0 : 0 < 1 / (-x + -1) := one_div_pos.mpr hu0
    have hv1 : 1 / (-x + -1) ≤ 1 := by
      rw [div_le_one hu0]
      exact hu1
    generalize 1 / (-x + -1) = v at hv hv0 hv1 ⊢
    have hw : 0 ≤ (-x + -1) - v := by linarith
    have hsq : ((-x + -1) - v) ^ 2 ≤ x ^ 2 + 2 * x := by
      nlinarith [mul_le_mul_of_nonneg_left hv1 hv0.le]
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hw] at h
    linarith
  · filter_upwards [Filter.eventually_le_atBot (-2)] with x hx
    have hu0 : (0 : ℝ) ≤ -x - 1 := by linarith
    have h := Real.sqrt_le_sqrt (show x ^ 2 + 2 * x ≤ (-x - 1) ^ 2 by nlinarith)
    rw [Real.sqrt_sq hu0] at h
    linarith
