import OMAStatements.S_mse_3919328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3919328.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 17) h
  push_cast at h'
  rw [show (1992 : ZMod 17) = 3 from rfl] at h'
  have key : ∀ a b : ZMod 17, a ^ 2 + 3 * a * b - 2 * b ^ 2 ≠ 3 := by decide
  exact key _ _ h'
