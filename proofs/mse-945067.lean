import OMAStatements.S_mse_945067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_945067.main := by
  intro h
  have := h 0 0
  norm_num at this
