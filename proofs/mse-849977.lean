import OMAStatements.S_mse_849977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_849977.main := by
  intro x hx
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg h (sq_nonneg (x ^ 2 - 2)), mul_nonneg h (sq_nonneg (x - 1)), sq_nonneg (x - 9 / 8)]
