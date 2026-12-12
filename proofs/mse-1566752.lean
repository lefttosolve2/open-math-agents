import OMAStatements.S_mse_1566752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1566752.main := by
  intro k n h
  have h7 := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at h7
  rw [show (7 : ZMod 7) = 0 by decide, zero_mul, zero_add] at h7
  revert h7
  generalize (n : ZMod 7) = x
  revert x
  decide
