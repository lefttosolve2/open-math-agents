import OMAStatements.S_mse_2255598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2255598.main := by
  constructor
  · first | (rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; norm_num [Nat.factorial]; done) | decide +kernel
  · first | (rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; norm_num [Nat.factorial]; done) | decide +kernel
