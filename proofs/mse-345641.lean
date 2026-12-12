import OMAStatements.S_mse_345641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_345641.main := by
  intro n h
  have h5 : ((n ^ 2 + n + 1 : ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by exact_mod_cast h)
  push_cast at h5
  generalize (n : ZMod 5) = x at h5
  revert x h5
  decide
