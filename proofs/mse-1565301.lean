import OMAStatements.S_mse_1565301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1565301.main := by
  intro x h
  nlinarith [Real.cos_le_one x, sq_nonneg (x - 2)]
