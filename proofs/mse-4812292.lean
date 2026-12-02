import OMAStatements.S_mse_4812292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4812292.main := by
  rintro ⟨p, h⟩
  have h0 := h 0
  have h1 := h Real.pi
  simp at h0 h1
  linarith
