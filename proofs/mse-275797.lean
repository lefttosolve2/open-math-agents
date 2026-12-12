import OMAStatements.S_mse_275797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_275797.main := by
  rintro ⟨x, y, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h'
  have key : ∀ a b : ZMod 5, 15 * a ^ 2 - 7 * b ^ 2 ≠ 9 := by decide
  exact key _ _ h'
