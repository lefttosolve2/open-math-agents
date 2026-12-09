import OMAStatements.S_mse_980102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_980102.main := by
  have hhi : Filter.Tendsto (fun x : ℝ => 8 / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have h := Real.cos_le_one (4 / x)
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h)]
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have h := Real.one_sub_sq_div_two_le_cos (x := 4 / x)
    have hx' : x ≠ 0 := hx.ne'
    have e : x * ((4 / x) ^ 2 / 2) = 8 / x := by
      first
      | (field_simp; ring)
      | (field_simp; done)
    nlinarith [mul_le_mul_of_nonneg_left h hx.le]
