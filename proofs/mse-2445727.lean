import OMAStatements.S_mse_2445727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2445727.main := by
  have h1 : Filter.Tendsto (fun x : ℝ => 1 + x) Filter.atBot Filter.atBot :=
    Filter.tendsto_atBot_add_const_left _ 1 Filter.tendsto_id
  have h2 : Filter.Tendsto (fun x : ℝ => 2 / (1 + x)) Filter.atBot (nhds 0) := tendsto_const_nhds.div_atBot h1
  have h3 : Filter.Tendsto (fun x : ℝ => -2 + 2 / (1 + x)) Filter.atBot (nhds (-2)) := by
    simpa using h2.const_add (-2)
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot (-1)] with x hx
  have hx1 : 1 + x ≠ 0 := by linarith
  rw [abs_of_neg (by linarith), eq_div_iff hx1, add_mul, div_mul_cancel₀ _ hx1]
  ring
