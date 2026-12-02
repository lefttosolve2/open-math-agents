import OMAStatements.S_mse_692014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_692014.main := by
  intro a n h
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  generalize (n : ZMod 3) = x at h3
  generalize (a : ZMod 3) = y at h3
  revert x y
  decide
