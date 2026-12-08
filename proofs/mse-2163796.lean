import OMAStatements.S_mse_2163796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2163796.main := by
  have h : Filter.Tendsto (fun x : ℝ => Real.exp x + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 Real.tendsto_exp_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp x - 1 ≠ 0 := by linarith
  rw [eq_div_iff h2, show 2 * x = x + x by ring, Real.exp_add]
  ring
