import OMAStatements.S_mse_2073487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2073487.main := by
  intro h
  have h1 := h 0 1 0 (by simp)
  omega
