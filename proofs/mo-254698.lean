import OMAStatements.S_mo_254698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · intro p hp
    rcases p with ⟨x, y, z⟩
    dsimp [OMA.S_mo_254698.V, OMA.S_mo_254698.g1, OMA.S_mo_254698.g2] at hp ⊢
    constructor <;> nlinarith
  · rintro ⟨x, y, z⟩
    simp [OMA.S_mo_254698.g1]
