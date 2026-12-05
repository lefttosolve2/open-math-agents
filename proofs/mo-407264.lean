import OMAStatements.S_mo_407264
import Mathlib

open OMA.S_mo_407264

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have key (z : ℂ) : objective h (-l) (-z) = objective h l z := by
    simp [objective]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by simpa using (key (-z)).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-z, key z⟩