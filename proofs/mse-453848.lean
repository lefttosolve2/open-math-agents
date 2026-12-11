import OMAStatements.S_mse_453848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_453848.main := by
  intro a b _ hb
  exact Irrational.ratCast_add a (irrational_sqrt_two.ratCast_mul hb)
