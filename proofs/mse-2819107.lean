import OMAStatements.S_mse_2819107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2819107.main := by
  intro n _ h
  have h0 : (n - 12) * (n + 14) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; linarith
  · right; linarith
