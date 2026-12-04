import OMAStatements.S_mo_184898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, h⟩
    exact ⟨-x, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by ring⟩
