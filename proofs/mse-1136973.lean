import OMAStatements.S_mse_1136973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1136973.main := by
  intro h
  obtain ⟨x, hx⟩ := h 2
  have := Real.sin_le_one x
  linarith
