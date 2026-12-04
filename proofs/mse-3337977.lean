import OMAStatements.S_mse_3337977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3337977.main := by
  intro x y h
  have h' := (ZMod.intCast_eq_intCast_iff ((x + y) ^ 5) 2 5).2 h
  apply (ZMod.intCast_eq_intCast_iff (x + y) 2 5).1
  push_cast at h' ⊢
  revert h'
  generalize (x : ZMod 5) = p
  generalize (y : ZMod 5) = q
  revert p q
  decide
