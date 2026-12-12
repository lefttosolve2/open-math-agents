import OMAStatements.S_mse_2397758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2397758.main := by
  intro x l hx h hl
  have h' : Filter.Tendsto (fun n => ‖x (n + 1)‖ / ‖x n‖) Filter.atTop (nhds |l|) := by
    refine h.abs.congr (fun n => ?_)
    simp only [abs_div, Real.norm_eq_abs]
  exact (summable_of_ratio_test_tendsto_lt_one hl (Filter.Eventually.of_forall hx) h').tendsto_atTop_zero
