import OMAStatements.S_mse_4031486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4031486.main := by
  intro k n h
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h5
  generalize (n : ZMod 5) = a at h5
  generalize (k : ZMod 5) = b at h5
  revert a b
  decide
