import OMAStatements.S_mse_935508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_935508.main := by
  intro h
  have := h 4 (by norm_num)
  norm_num at this
