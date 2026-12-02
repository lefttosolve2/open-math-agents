import OMAStatements.S_mse_7473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_7473.main := by
  intro a n m _
  exact Nat.pow_sub_one_gcd_pow_sub_one a n m
