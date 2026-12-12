import OMAStatements.S_mse_2435185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2435185.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  rw [show (3 : ZMod 3) = 0 from rfl, show (13 : ZMod 3) = 1 from rfl, show (4 : ZMod 3) = 1 from rfl] at h'
  have key : ∀ a b : ZMod 3, 0 * a ^ 2 ≠ 1 + 1 * b ^ 2 := by decide
  exact key _ _ h'
