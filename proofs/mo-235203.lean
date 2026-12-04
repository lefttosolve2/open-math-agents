import OMAStatements.S_mo_235203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨?_, ?_⟩
  · intro a
    rw [isUnit_iff_ne_zero]
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  · intro z
    constructor
    · intro h
      by_contra hz
      have h1 := h 1 (-z) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz))
      simp at h1
    · intro hz a u hu
      subst hz
      simpa using hu
