import OMAStatements.S_mse_2931381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2931381.main := by
  intro a h
  have h0 := h 0
  linarith
