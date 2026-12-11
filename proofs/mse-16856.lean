import OMAStatements.S_mse_16856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_16856.main := by
  intro α A B h x hx ha
  exact hx (h ha)
