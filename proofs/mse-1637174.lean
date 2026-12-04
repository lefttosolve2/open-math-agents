import OMAStatements.S_mse_1637174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1637174.main := by
  intro a b c x y z h
  have hs : (a * y - b * x) ^ 2 + (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2 = 0 := by linear_combination h
  have n1 := sq_nonneg (a * y - b * x)
  have n2 := sq_nonneg (a * z - c * x)
  have n3 := sq_nonneg (b * z - c * y)
  have e1 : a * y - b * x = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have e2 : a * z - c * x = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  linear_combination e1 + e2
