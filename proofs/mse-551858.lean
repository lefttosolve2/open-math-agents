import OMAStatements.S_mse_551858
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_551858.main := by
  intro x hx
  have := Real.one_sub_inv_le_log_of_pos hx
  simpa [one_div] using this
