import OMAStatements.S_mse_1137190
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1137190.main := by
  intro p h
  exact Polynomial.eq_zero_of_infinite_isRoot p h
