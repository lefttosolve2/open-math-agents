import OMAStatements.S_mo_433431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun x y h => by simpa using h, fun x => ?_, ?_⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by push_cast at hy; omega⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, by push_cast; ring⟩
  · intro h
    have := @h 0 1 (by decide)
    exact absurd this (by decide)
