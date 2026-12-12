import OMAStatements.S_mse_1748015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1748015.main := by
  rintro ⟨x, y, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at h'
  have key : ∀ a b : ZMod 11, a ^ 5 - b ^ 2 ≠ 4 := by decide
  exact key _ _ h'
