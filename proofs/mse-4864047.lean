import OMAStatements.S_mse_4864047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4864047.main := by
  intro n
  have := Finset.sum_range_reflect (fun k => (n.factorial : ℚ) / (k.factorial : ℚ)) (n + 1)
  simpa using this
