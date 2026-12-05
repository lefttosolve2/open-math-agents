import OMAStatements.S_mse_4791827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4791827.main := by
  intro a b c
  constructor
  · intro h
    nlinarith [sq_nonneg (a + b + c)]
  · intro h
    nlinarith [sq_nonneg (a + b + c)]
