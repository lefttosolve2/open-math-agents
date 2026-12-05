import OMAStatements.S_mse_1794072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1794072.main := by
  intro n m h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h' := congrArg (Nat.cast : ℕ → ZMod 5) h
    push_cast at h'
    rw [pow_mul (2 : ZMod 5) 2 k, pow_mul (3 : ZMod 5) 2 k, show (2 : ZMod 5) ^ 2 = 4 by decide,
      show (3 : ZMod 5) ^ 2 = 4 by decide] at h'
    have p4 : ∀ j : ℕ, (4 : ZMod 5) ^ j = 1 ∨ (4 : ZMod 5) ^ j = 4 := by
      intro j
      induction j with
      | zero => left; exact pow_zero _
      | succ j ih => rcases ih with h1 | h1 <;> rw [pow_succ, h1] <;> decide
    have key : ∀ a : ZMod 5, a ^ 2 ≠ 1 + 1 ∧ a ^ 2 ≠ 4 + 4 := by decide
    rcases p4 k with h1 | h1 <;> rw [h1] at h'
    · exact (key _).1 h'.symm
    · exact (key _).2 h'.symm
  · have h' := congrArg (Nat.cast : ℕ → ZMod 3) h
    push_cast at h'
    rw [pow_succ (2 : ZMod 3) (2 * k), pow_succ (3 : ZMod 3) (2 * k), pow_mul (2 : ZMod 3) 2 k,
      show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul, show (3 : ZMod 3) = 0 from rfl,
      mul_zero, add_zero] at h'
    have key : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide
    exact key _ h'.symm
