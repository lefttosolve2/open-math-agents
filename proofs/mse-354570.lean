import OMAStatements.S_mse_354570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_354570.main := by
  intro G _ a n hn h1 h2
  exact orderOf_eq_of_pow_and_pow_div_prime hn h1 h2
