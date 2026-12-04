import OMAStatements.S_mse_245378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_245378.main := by
  intro a
  have h : ((a ^ 7 : ℤ) : ZMod 42) = ((a : ℤ) : ZMod 42) := by
    push_cast
    generalize (a : ZMod 42) = x
    revert x
    decide
  exact (ZMod.intCast_eq_intCast_iff (a ^ 7) a 42).mp h
