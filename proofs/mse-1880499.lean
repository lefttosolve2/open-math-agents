import OMAStatements.S_mse_1880499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1880499.main := by
  rintro n ⟨k, hk⟩
  have h := congrArg (Int.cast : ℤ → ZMod 4) hk
  push_cast at h
  generalize (n : ZMod 4) = a at h
  generalize (k : ZMod 4) = b at h
  revert a b
  decide
