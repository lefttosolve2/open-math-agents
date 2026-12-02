import OMAStatements.S_mse_1922356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1922356.main := by
  intro h
  have h' := h 8 4 (by norm_num)
  omega
