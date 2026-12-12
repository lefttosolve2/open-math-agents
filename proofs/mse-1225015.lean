import OMAStatements.S_mse_1225015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1225015.main := by
  intro x y h
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h5
  generalize (y : ZMod 5) = a at h5
  generalize (x : ZMod 5) = b at h5
  revert a b
  decide
