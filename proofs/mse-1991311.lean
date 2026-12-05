import OMAStatements.S_mse_1991311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1991311.main := by
  intro a b c
  nlinarith [sq_nonneg (a - b * c), sq_nonneg (b - a * c), sq_nonneg (c - a * b)]
