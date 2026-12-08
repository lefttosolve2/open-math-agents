import OMAStatements.S_mse_583126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_583126.main := by
  intro x y h
  have h13 := congrArg (Int.cast : ℤ → ZMod 13) h
  push_cast at h13
  generalize (x : ZMod 13) = a at h13
  generalize (y : ZMod 13) = b at h13
  revert a b
  decide
