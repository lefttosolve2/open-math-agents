import OMAStatements.S_mo_186445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have h0 := h (Pi.single 0 1) (by simp)
  have h1 := h (Pi.single 1 1) (by simp)
  have h2 := h (Pi.single 2 1) (by simp)
  simp [Fin.sum_univ_three, Pi.single_apply] at h0 h1 h2 ⊢
  linarith
