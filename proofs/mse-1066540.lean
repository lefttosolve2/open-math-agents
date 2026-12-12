import OMAStatements.S_mse_1066540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1066540.main := by
  intro x h
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith [sq_nonneg (x - 1)]
