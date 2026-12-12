import OMAStatements.S_mse_1998326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1998326.main := by
  intro n h
  have := h (n + 1)
  omega
