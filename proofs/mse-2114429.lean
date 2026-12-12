import OMAStatements.S_mse_2114429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2114429.main := by
  rintro ⟨x, y, z, h⟩
  have h8 := congrArg (fun t : ℤ => (t : ZMod 8)) h
  push_cast at h8
  have hs : ∀ t : ZMod 8, t ^ 2 = 0 ∨ t ^ 2 = 1 ∨ t ^ 2 = 4 := by decide
  rcases hs (x : ZMod 8) with h1 | h1 | h1 <;> rcases hs (y : ZMod 8) with h2 | h2 | h2 <;>
    rcases hs (z : ZMod 8) with h3 | h3 | h3 <;> rw [h1, h2, h3] at h8 <;> revert h8 <;> decide
