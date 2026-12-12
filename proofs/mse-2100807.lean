import OMAStatements.S_mse_2100807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2100807.main := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  have h2 : |x| = -1 := hx
  have := abs_nonneg x
  linarith
