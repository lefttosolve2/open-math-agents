import OMAStatements.S_mse_266507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_266507.main := by
  rintro ⟨k, h⟩
  have hall : ∀ x : ZMod 9, x ^ 2 ≠ 3 := by decide
  have h2 := congrArg (Nat.cast : ℕ → ZMod 9) h
  push_cast at h2
  rw [show (10200300040000100004000300201 : ZMod 9) = 3 by decide +kernel] at h2
  exact hall _ h2
