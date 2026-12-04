import OMAStatements.S_mo_184898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hk]; ring⟩
