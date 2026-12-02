import OMAStatements.S_mse_475549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_475549.main := by
  intro x hx h
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have := h (x / 2) (by linarith)
  linarith
