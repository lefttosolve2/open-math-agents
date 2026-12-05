import OMAStatements.S_mse_2225355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2225355.main := by
  intro a b c d
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_right]
