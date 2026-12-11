import OMAStatements.S_mse_720517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_720517.main := by
  intro x hx
  rw [one_div, Real.arctan_inv_of_pos hx]
  ring
