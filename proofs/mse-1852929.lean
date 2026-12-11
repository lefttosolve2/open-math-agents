import OMAStatements.S_mse_1852929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1852929.main := by
  rintro ⟨x, y, h⟩
  have h2 := congrArg (fun w : ℤ => (w : ZMod 16)) h
  push_cast at h2
  have c : ∀ a : ZMod 16, a ^ 4 = 0 ∨ a ^ 4 = 1 := by decide
  rcases c (x : ZMod 16) with h1 | h1 <;> rcases c (y : ZMod 16) with h3 | h3 <;> rw [h1, h3] at h2 <;> revert h2 <;> decide
