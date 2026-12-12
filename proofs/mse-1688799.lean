import OMAStatements.S_mse_1688799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1688799.main := by
  rintro ⟨x, y, h⟩
  have key : ∀ a b : ZMod 11, a ^ 2 + b ^ 5 ≠ 13 ^ 17 := by decide
  have h' := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at h'
  exact key _ _ h'
