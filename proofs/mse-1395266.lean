import OMAStatements.S_mse_1395266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1395266.main := by
  intro x hx y _ hxy
  have hx' : (0 : ℝ) < x := hx
  have h1 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx'.le (by norm_num)
  have h2 : 1 / y ^ 3 < 1 / x ^ 3 := one_div_lt_one_div_of_lt (pow_pos hx' 3) h1
  show 1 / y ^ 3 - y ^ 3 < 1 / x ^ 3 - x ^ 3
  linarith
