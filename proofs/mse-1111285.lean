import OMAStatements.S_mse_1111285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1111285.main := by
  intro p h
  apply Polynomial.funext
  intro r
  simpa using h r
