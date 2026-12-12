import OMAStatements.S_mse_1462943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1462943.main := by
  intro x h
  have hx : x ≤ 1 := by nlinarith
  nlinarith [sq_nonneg x]
