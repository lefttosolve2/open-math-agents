import OMAStatements.S_mse_1737021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1737021.main := by
  intro r
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : ((r ^ 4 + 1 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    push_cast at h'
    have key : ∀ a : ZMod 3, a ^ 4 + 1 ≠ 0 := by decide
    exact key _ h'
  · have h' : ((r ^ 4 + 1 : ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
    push_cast at h'
    have key : ∀ a : ZMod 5, a ^ 4 + 1 ≠ 0 := by decide
    exact key _ h'
  · have h' : ((r ^ 4 + 1 : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h
    push_cast at h'
    have key : ∀ a : ZMod 7, a ^ 4 + 1 ≠ 0 := by decide
    exact key _ h'
