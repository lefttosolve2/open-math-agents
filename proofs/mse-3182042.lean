import OMAStatements.S_mse_3182042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3182042.main := by
  intro f h x
  have h0 := h 0 0
  have hx := h x x
  simp only [sub_self] at h0 hx
  nlinarith
