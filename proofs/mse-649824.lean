import OMAStatements.S_mse_649824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_649824.main := by
  rintro ⟨x, y, h⟩
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  generalize (x : ZMod 3) = u at h3
  generalize (y : ZMod 3) = v at h3
  revert u v
  decide
