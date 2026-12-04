import OMAStatements.S_mse_1330216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1330216.main := by
  rintro ⟨m, n, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at h'
  generalize (m : ZMod 7) = x at h'
  generalize (n : ZMod 7) = y at h'
  revert x y
  decide
