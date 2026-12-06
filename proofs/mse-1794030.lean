import OMAStatements.S_mse_1794030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1794030.main := by
  have h2 : Filter.Tendsto (fun x : ℝ => 2 * x⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    exact div_nonneg (by linarith [Real.neg_one_le_sin x]) (abs_nonneg x)
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [abs_of_pos hx, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sin_le_one x]) (inv_nonneg.mpr hx.le)
