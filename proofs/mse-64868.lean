import OMAStatements.S_mse_64868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_64868.main := by
  intro a b c
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
