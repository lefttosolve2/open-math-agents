import OMAStatements.S_mse_423273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_423273.main := by
  intro α β f y
  exact f.apply_symm_apply y
