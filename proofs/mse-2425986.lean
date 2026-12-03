import OMAStatements.S_mse_2425986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2425986.main := by
  intro x y h
  have key : ∀ a b : ZMod 9, a ^ 3 + 117 * b ^ 3 ≠ 5 := by decide
  apply key (x : ZMod 9) (y : ZMod 9)
  have hc := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at hc
  exact hc
