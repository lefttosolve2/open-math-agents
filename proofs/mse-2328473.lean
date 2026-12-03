import OMAStatements.S_mse_2328473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2328473.main := by
  intro a b c d h
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  norm_num at h1 h2 h3 h4 ⊢
  linarith
