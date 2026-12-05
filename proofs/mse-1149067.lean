import OMAStatements.S_mse_1149067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1149067.main := by
  intro α A
  constructor
  · rintro rfl x hx
    simp at hx
  · intro h
    ext x
    simp [h x]
