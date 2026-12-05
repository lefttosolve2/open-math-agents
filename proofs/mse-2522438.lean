import OMAStatements.S_mse_2522438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2522438.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at h'
  rw [show (7 : ZMod 7) = 0 from rfl, zero_mul, sub_zero] at h'
  have key : ∀ a : ZMod 7, a ^ 2 ≠ -1 := by decide
  exact key _ h'
