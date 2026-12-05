import OMAStatements.S_mse_879276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_879276.main := by
  intro h
  have h1 := h 1 1
  rw [mul_one, Matrix.trace_one, Fintype.card_fin] at h1
  norm_num at h1
