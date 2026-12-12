import OMAStatements.S_mse_470375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_470375.main := by
  intro a b c h
  nlinarith [sq_nonneg (a - 25 / 19), sq_nonneg (b - 10 / 19), sq_nonneg (c - 15 / 19)]
