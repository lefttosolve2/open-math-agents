import OMAStatements.S_mse_2371218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2371218.main := by
  intro h
  have h0 := h 1 1 0
  simp at h0
