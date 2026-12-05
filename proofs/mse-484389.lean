import OMAStatements.S_mse_484389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_484389.main := by
  intro x n hx hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Real.rpow_lt_rpow_of_exponent_lt hx
  apply one_div_lt_one_div_of_lt hn'
  linarith
