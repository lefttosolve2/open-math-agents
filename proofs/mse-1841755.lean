import OMAStatements.S_mse_1841755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1841755.main := by
  intro h
  have := h 2 1 0
  norm_num at this
