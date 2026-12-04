import OMAStatements.S_mse_1166877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1166877.main := by
  intro n h
  have h' : ((5 * n ^ 2 + 15 : ℤ) : ZMod 17) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr h
  push_cast at h'
  have key : ∀ a : ZMod 17, 5 * a ^ 2 + 15 ≠ 0 := by decide
  exact key _ h'
