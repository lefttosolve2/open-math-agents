import OMAStatements.S_mse_1536833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1536833.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  have key : ∀ a b : ZMod 3, a ^ 3 - a ≠ b ^ 2 + 1 := by decide
  exact key _ _ h'
