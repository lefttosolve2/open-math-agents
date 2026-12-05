import OMAStatements.S_mse_3669895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3669895.main := by
  refine ⟨by decide, fun x hx => ?_⟩
  have h := (ZMod.intCast_eq_intCast_iff _ _ 23).mpr hx
  push_cast at h
  apply (ZMod.intCast_eq_intCast_iff _ _ 23).mp
  push_cast
  generalize (x : ZMod 23) = r at h ⊢
  revert r
  decide
