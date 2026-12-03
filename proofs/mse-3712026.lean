import OMAStatements.S_mse_3712026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3712026.main := by
  intro p h
  exact not_not.1 h
