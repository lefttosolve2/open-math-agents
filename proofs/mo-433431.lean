import OMAStatements.S_mo_433431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    change 2 * a = 2 * b at h
    omega
  · intro x
    exact ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  · intro h
    have he : (0 : ZMod 2) = 1 := h (a₁ := 0) (a₂ := 1) (by decide)
    exact zero_ne_one he
