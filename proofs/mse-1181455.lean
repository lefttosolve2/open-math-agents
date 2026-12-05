import OMAStatements.S_mse_1181455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1181455.main := by
  intro c
  constructor
  · intro h
    have := h 0 0 1
    linarith
  · rintro rfl x y z
    ring
