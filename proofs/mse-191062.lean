import OMAStatements.S_mse_191062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_191062.main := by
  intro F _ a b h
  exact mul_eq_zero.1 h
