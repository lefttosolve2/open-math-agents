import OMAStatements.S_mse_2633788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2633788.main := by
  intro a b h
  by_contra hc
  push_neg at hc
  have := h ((a + b) / 2) (by linarith)
  linarith
