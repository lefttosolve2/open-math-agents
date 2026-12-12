import OMAStatements.S_mse_4677613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4677613.main := by
  intro a b h
  by_contra hab
  push_neg at hab
  have := h ((a + b) / 2) (by linarith)
  linarith
