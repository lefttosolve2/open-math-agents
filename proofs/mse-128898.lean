import OMAStatements.S_mse_128898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_128898.main := by
  intro a b c h
  nlinarith [sq_nonneg (a - (a + b + c) - 2 * (a + c))]
