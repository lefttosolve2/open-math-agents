import OMAStatements.S_mse_470807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_470807.main := by
  intro m n
  exact Nat.gcd_mul_lcm m n
