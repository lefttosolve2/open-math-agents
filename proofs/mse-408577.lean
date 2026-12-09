import OMAStatements.S_mse_408577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_408577.main := by
  rintro p ⟨m, h⟩
  have key : ∀ x y : ZMod 3, x ^ 2 ≠ 24 * y + 17 := by decide
  apply key m p
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h
