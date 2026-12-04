import OMAStatements.S_mse_202362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_202362.main := by
  constructor
  · intro h
    have := h 2 1 0
    norm_num at this
  · intro h
    have := h 1 2 0
    norm_num at this
