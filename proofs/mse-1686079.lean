import OMAStatements.S_mse_1686079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1686079.main := by
  intro x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hl, mul_comm]
