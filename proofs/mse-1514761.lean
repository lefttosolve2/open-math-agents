import OMAStatements.S_mse_1514761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1514761.main := by
  have h : Filter.Tendsto (fun x : ℝ => 1 / (6 * x)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  have hl : Filter.Tendsto (fun x : ℝ => 1 - 1 / (6 * x)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun x : ℝ => 1 - 1 / (6 * x)) Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h
    rwa [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have he0 : 0 < 1 / x := one_div_pos.mpr hx0
    have hsl := Real.sin_gt_sub_cube he0
    have he1 : 1 / x ≤ 1 := by
      rw [div_le_one hx0]
      exact hx
    have hxe : x * (1 / x) = 1 := by field_simp
    rw [show (1 : ℝ) / (6 * x) = 1 / x / 6 by ring]
    generalize 1 / x = e at hsl he0 he1 hxe ⊢
    have hxe3 : x * e ^ 3 = e ^ 2 := by
      rw [show x * e ^ 3 = (x * e) * e ^ 2 by ring, hxe, one_mul]
    have he2 : e ^ 2 ≤ e := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hsl hx0]
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have he0 : 0 < 1 / x := one_div_pos.mpr hx0
    have hxe : x * (1 / x) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le he0.le) hx0.le]
