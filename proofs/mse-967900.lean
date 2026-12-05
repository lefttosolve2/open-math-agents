import OMAStatements.S_mse_967900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_967900.main := by
  intro a h
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 5) 4).2 (by exact_mod_cast h)
  push_cast at h4
  generalize (a : ZMod 4) = x at h4
  revert x
  decide
