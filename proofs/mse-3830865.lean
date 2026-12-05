import OMAStatements.S_mse_3830865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3830865.main := by
  intro a b c d h
  nlinarith [sq_nonneg (a + b + 2), sq_nonneg (c - d)]
