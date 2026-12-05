import OMAStatements.S_mse_774563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_774563.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at h'
  revert h'
  generalize (x : ZMod 11) = a
  generalize (y : ZMod 11) = b
  revert a b
  decide +kernel
