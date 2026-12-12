import OMAStatements.S_mse_1922275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1922275.main := by
  rintro ⟨x, y, h⟩
  have hall : ∀ a b : ZMod 5, 15 * a ^ 2 - 7 * b ^ 2 ≠ 16 := by decide
  have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h2
  exact hall _ _ h2
