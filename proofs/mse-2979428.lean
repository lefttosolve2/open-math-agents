import OMAStatements.S_mse_2979428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2979428.main := by
  rintro ⟨x, y, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 13) h
  push_cast at h'
  have key : ∀ a b : ZMod 13, a ^ 2 ≠ 7 + 13 * b ^ 2 := by decide
  exact key _ _ h'
