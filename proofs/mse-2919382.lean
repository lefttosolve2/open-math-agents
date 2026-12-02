import OMAStatements.S_mse_2919382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2919382.main := by
  intro A _ I J
  exact Ideal.mul_le_inf
