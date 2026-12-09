import OMAStatements.S_mse_172261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_172261.main := by
  intro x y h
  have h1 : (x - y) * (x ^ 2 + x * y + y ^ 2 + 1) = 0 := by linear_combination h
  have h2 : 0 < x ^ 2 + x * y + y ^ 2 + 1 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have h3 := (mul_eq_zero.mp h1).resolve_right h2.ne'
  linarith
