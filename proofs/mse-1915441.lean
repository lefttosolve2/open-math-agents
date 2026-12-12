import OMAStatements.S_mse_1915441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1915441.main := by
  rintro ⟨x, y, h⟩
  have hall : ∀ a b : ZMod 5, a ^ 4 + 131 ≠ 3 * b ^ 4 := by decide
  have h2 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h2
  exact hall _ _ h2
