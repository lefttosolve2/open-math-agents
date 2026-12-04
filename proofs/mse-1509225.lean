import OMAStatements.S_mse_1509225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1509225.main := by
  rintro ⟨x, y, z, h⟩
  have h2 := congrArg (fun w : ℤ => (w : ZMod 9)) h
  push_cast at h2
  have c : ∀ a : ZMod 9, a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = 8 := by decide
  rcases c (x : ZMod 9) with h1 | h1 | h1 <;> rcases c (y : ZMod 9) with h3 | h3 | h3 <;> rcases c (z : ZMod 9) with h4 | h4 | h4 <;> rw [h1, h3, h4] at h2 <;> revert h2 <;> decide
