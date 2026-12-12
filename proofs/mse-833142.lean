import OMAStatements.S_mse_833142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_833142.main := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  linarith
