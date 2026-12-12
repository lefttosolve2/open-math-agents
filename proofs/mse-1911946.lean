import OMAStatements.S_mse_1911946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1911946.main := by
  intro p a
  exact Polynomial.modByMonic_X_sub_C_eq_C_eval p a
