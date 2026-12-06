import OMAStatements.S_mse_2423905
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2423905.main := by
  intro p q r hp hq hr h
  have h1 : (p * q + r * q - 2 * p * r) ^ 2 = 0 := by linear_combination h
  have h2 : p * q + r * q - 2 * p * r = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
  rw [div_add_div _ _ hp hr, div_eq_div_iff (mul_ne_zero hp hr) hq]
  linear_combination h2
