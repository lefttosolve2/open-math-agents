import OMAStatements.S_mse_2062904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2062904.main := by
  have hh : Filter.Tendsto (fun x : ℝ => ((1 : ℝ) / 2) ^ x) Filter.atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hp : 0 ≤ 1 / x := by positivity
    have hpi := Real.pi_gt_three
    have h1 : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    exact Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith)) x
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hp : 0 ≤ 1 / x := by positivity
    have hpi := Real.pi_gt_three
    have h1 : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    have hs0 : 0 ≤ Real.sin (1 / x) := Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith)
    have hs1 : Real.sin (1 / x) ≤ 1 / 2 := (Real.sin_le hp).trans h1
    exact Real.rpow_le_rpow hs0 hs1 (by linarith)
