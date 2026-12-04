import OMAStatements.S_mse_2295377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2295377.main := by
  rintro ⟨x, y, h⟩
  have key : ∀ a b : ZMod 4, a ^ 2 - 7 * b ^ 2 ≠ 67 := by decide
  have h' := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h'
  exact key _ _ h'
