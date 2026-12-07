import OMAStatements.S_mse_3753851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3753851.main := by
  intro x hx
  rw [integral_one_div_one_add_sq, integral_one_div_one_add_sq, one_div x,
    Real.arctan_inv_of_pos hx, Real.arctan_one]
  ring
