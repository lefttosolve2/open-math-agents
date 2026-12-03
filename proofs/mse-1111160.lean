import OMAStatements.S_mse_1111160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1111160.main := by
  intro h
  obtain ⟨y, hy⟩ := h 0
  simp at hy
