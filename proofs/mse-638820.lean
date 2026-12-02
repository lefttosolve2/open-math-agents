import OMAStatements.S_mse_638820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_638820.main := by
  intro a b c
  exact (pow_mul a b c).symm
