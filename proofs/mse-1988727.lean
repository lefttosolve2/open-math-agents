import OMAStatements.S_mse_1988727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1988727.main := by
  intro n hn
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  exact one_div_lt_one_div_of_lt h2 h1
