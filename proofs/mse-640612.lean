import OMAStatements.S_mse_640612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_640612.main := by
  intro p q
  exact Polynomial.reverse_mul_of_domain p q
