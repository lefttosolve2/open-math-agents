import OMAStatements.S_mse_2201496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2201496.main := by
  intro a b c ha hb hc h
  have hab : a + b ≠ 0 := by positivity
  have hbc : b + c ≠ 0 := by positivity
  have habc : a + b + c ≠ 0 := by positivity
  rw [div_add_div _ _ hab hbc, div_eq_div_iff (mul_ne_zero hab hbc) habc] at h
  have key : a ^ 2 + c ^ 2 - b ^ 2 = a * c := by linear_combination h
  rw [key, div_eq_iff (by positivity)]
  ring
