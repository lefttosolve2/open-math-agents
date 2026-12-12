import OMAStatements.S_mse_321456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_321456.main := by
  intro x h0 h
  by_contra hne
  have hp : 0 < x := lt_of_le_of_ne h0 (Ne.symm hne)
  have := h (x / 2) (by linarith)
  linarith
