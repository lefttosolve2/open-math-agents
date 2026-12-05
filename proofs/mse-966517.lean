import OMAStatements.S_mse_966517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_966517.main := by
  rintro ⟨a, b, h⟩
  have key : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
  apply key a b
  have := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at this
  rw [this]
  rfl
