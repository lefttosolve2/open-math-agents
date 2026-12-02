import OMAStatements.S_mse_1237329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1237329.main := by
  constructor
  · intro a b h
    have h' : -3 * a + 4 = -3 * b + 4 := h
    linarith
  · intro y
    refine ⟨(4 - y) / 3, ?_⟩
    show -3 * ((4 - y) / 3) + 4 = y
    ring
