import OMAStatements.S_mse_4487764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4487764.main := by
  intro a b ha hb h hab
  have h1 : (b - a) * (a ^ 2 + a * b + b ^ 2 - a - b) = 0 := by linear_combination h
  have h2 : a ^ 2 + a * b + b ^ 2 - a - b = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  have h3 : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
  nlinarith [add_pos ha hb]
