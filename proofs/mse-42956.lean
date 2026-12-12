import OMAStatements.S_mse_42956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_42956.main := by
  intro x y z h
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at h9
  generalize (x : ZMod 9) = a at h9
  generalize (y : ZMod 9) = b at h9
  generalize (z : ZMod 9) = c at h9
  have hc : ∀ u : ZMod 9, u ^ 3 = 0 ∨ u ^ 3 = 1 ∨ u ^ 3 = 8 := by decide
  rcases hc a with h1 | h1 | h1 <;> rcases hc b with h2 | h2 | h2 <;>
    rcases hc c with h3 | h3 | h3 <;> rw [h1, h2, h3] at h9 <;> revert h9 <;> decide
