import OMAStatements.S_mse_1461620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1461620.main := by
  intro X R hr ht
  constructor
  · intro x
    exact ⟨hr x, hr x⟩
  · intro x y h
    exact ⟨h.2, h.1⟩
  · intro x y z h1 h2
    exact ⟨ht _ _ _ h1.1 h2.1, ht _ _ _ h2.2 h1.2⟩
