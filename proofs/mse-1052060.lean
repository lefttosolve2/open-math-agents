import OMAStatements.S_mse_1052060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1052060.main := by
  intro a b h
  have h' := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h'
  have key : ∀ x y : ZMod 4, x ^ 2 - 4 * y - 3 ≠ 0 := by decide
  exact key _ _ h'
