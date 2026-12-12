import OMAStatements.S_mse_1480370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1480370.main := by
  have h : Filter.Tendsto (fun x : ℝ => 1 - 1 / (x + 1)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  rw [eq_div_iff hx1.ne', sub_mul, one_div_mul_cancel hx1.ne']
  ring
