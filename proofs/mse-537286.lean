import OMAStatements.S_mse_537286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_537286.main := by
  rintro n ⟨a, rfl⟩ ⟨b, hb⟩
  have h4 := congrArg (Nat.cast : ℕ → ZMod 4) hb
  push_cast at h4
  revert h4
  generalize (a : ZMod 4) = x
  generalize (b : ZMod 4) = y
  revert x y
  decide
