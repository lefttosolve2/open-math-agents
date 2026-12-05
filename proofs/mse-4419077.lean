import OMAStatements.S_mse_4419077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4419077.main := by
  intro h
  have h0 := h.1 (a₁ := 0) (a₂ := -2) (by norm_num)
  norm_num at h0
