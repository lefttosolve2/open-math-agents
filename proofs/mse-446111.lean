import OMAStatements.S_mse_446111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_446111.main := by
  intro α A B h
  exact Set.inter_eq_left.2 h
