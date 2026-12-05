import OMAStatements.S_mse_1189778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1189778.main := by
  intro x y h
  constructor
  · nlinarith [sq_nonneg (y + 1), sq_nonneg (x + y + 5)]
  · nlinarith [sq_nonneg (y + 1), sq_nonneg (x + y + 2)]
