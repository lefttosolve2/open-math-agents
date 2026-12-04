import OMAStatements.S_mse_1482843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1482843.main := by
  intro h
  have := h 1 1 odd_one odd_one
  norm_num at this
