import OMAStatements.S_oeis_a164704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a164704.main := by
  rintro n ⟨-, ⟨m, q, r, -, -, hn, h⟩, -⟩
  have e := congrArg (Nat.cast : ℕ → ZMod 9) h
  have f := congrArg (Nat.cast : ℕ → ZMod 9) hn
  push_cast at e f
  rw [show (10 : ZMod 9) = 1 by rfl, one_pow, mul_one, ← f] at e
  rw [← ZMod.val_natCast]
  generalize (n : ZMod 9) = a at e ⊢
  revert a; decide
