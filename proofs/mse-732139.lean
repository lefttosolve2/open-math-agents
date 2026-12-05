import OMAStatements.S_mse_732139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_732139.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at h'
  rw [show (10000 : ZMod 7) = 4 from rfl] at h'
  have key : ∀ a b : ZMod 7, a ^ 3 + 4 ≠ b ^ 3 := by decide
  exact key _ _ h'
