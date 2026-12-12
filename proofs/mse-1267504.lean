import OMAStatements.S_mse_1267504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1267504.main := by
  intro a b c hab hbc hca
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h3 : c - a ≠ 0 := sub_ne_zero.mpr hca
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  ring
