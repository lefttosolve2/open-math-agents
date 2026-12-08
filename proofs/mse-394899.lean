import OMAStatements.S_mse_394899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_394899.main := by
  have hq : Filter.Tendsto (fun x : ℝ => 1 / Real.sqrt x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [Real.norm_eq_abs]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA2 := Real.sq_sqrt (show (0 : ℝ) ≤ x + 1 by linarith)
  have hB2 := Real.sq_sqrt hx.le
  rw [abs_of_nonneg (sub_nonneg.mpr h1), le_div_iff₀ hs]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Real.sqrt_nonneg (x + 1))]
