import OMAStatements.S_mse_1647431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1647431.main := by
  intro x _
  nlinarith [sq_nonneg (Real.exp x - 1 / 2)]
