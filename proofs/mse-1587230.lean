import OMAStatements.S_mse_1587230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1587230.main := by
  intro a b c d h
  have hd : d = b + c - a := by linarith
  subst hd
  nlinarith [sq_nonneg (a - b)]
