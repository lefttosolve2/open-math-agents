import OMAStatements.S_mo_433431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have h' : 2 * a = 2 * b := h
    omega
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd x 2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [hy]
      norm_num
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [hy]
      norm_num
  · intro h
    have h01 : (0 : ZMod 2) = 1 := h (by decide)
    revert h01
    decide
