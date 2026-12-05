import OMAStatements.S_mse_4004210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4004210.main := by
  intro h
  have := h 16 4 2 (by norm_num) (by norm_num)
  norm_num at this
