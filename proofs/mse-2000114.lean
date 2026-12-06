import OMAStatements.S_mse_2000114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2000114.main := by
  intro x h
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · linarith
  · linarith
