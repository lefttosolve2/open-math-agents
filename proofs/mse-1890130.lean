import OMAStatements.S_mse_1890130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1890130.main := by
  rintro ⟨x, y, z, w, h⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 16) h
  push_cast at h'
  have k : ∀ a : ZMod 16, a ^ 4 = 0 ∨ a ^ 4 = 1 := by decide
  rcases k (x : ZMod 16) with hx | hx <;> rcases k (y : ZMod 16) with hy | hy <;>
    rcases k (z : ZMod 16) with hz | hz <;> rcases k (w : ZMod 16) with hw | hw <;>
    rw [hx, hy, hz, hw] at h' <;> revert h' <;> decide
