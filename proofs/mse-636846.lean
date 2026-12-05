import OMAStatements.S_mse_636846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_636846.main := by
  intro n
  refine (ZMod.intCast_eq_intCast_iff _ _ 40).mp ?_
  push_cast
  generalize (n : ZMod 40) = x
  revert x
  decide +kernel
