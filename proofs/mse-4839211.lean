import OMAStatements.S_mse_4839211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4839211.main := by
  intro a b h
  have h' := (ZMod.intCast_eq_intCast_iff (a ^ 2 + b ^ 2) 3 4).2 (by exact_mod_cast h)
  push_cast at h'
  generalize (a : ZMod 4) = x at h'
  generalize (b : ZMod 4) = y at h'
  revert x y
  decide
