import OMAStatements.S_mse_2074729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2074729.main := by
  rintro ⟨x, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  have key : ∀ a : ZMod 3, a ^ 3 + 118 * a ^ 2 + 24 * a ≠ 1003 := by decide
  exact key _ h'
