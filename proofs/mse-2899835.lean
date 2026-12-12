import OMAStatements.S_mse_2899835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2899835.main := by
  intro x y hx hxy
  constructor <;> linarith
