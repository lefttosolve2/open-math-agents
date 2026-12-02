import OMAStatements.S_mse_3983738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3983738.main := by
  intro x hx
  have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by intro h; linarith)
  linarith
