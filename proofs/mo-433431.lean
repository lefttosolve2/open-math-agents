import OMAStatements.S_mo_433431
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => by simp only at h; omega, fun x => ?_, ?_⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Iff.rfl
  · intro h
    have := @h 0 1 (by decide)
    exact absurd this (by decide)
