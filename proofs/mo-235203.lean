import OMAStatements.S_mo_235203
import Mathlib

open OMA.S_mo_235203 in
theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨?_, ?_⟩
  · intro a
    rw [isUnit_iff_ne_zero]
    intro h
    have := congrArg Complex.re h
    simp at this
  · intro z
    constructor
    · intro h
      by_contra hz
      have h1 := h 1 (-z) (by simpa using hz)
      simp at h1
    · rintro rfl a u hu
      simpa using hu
