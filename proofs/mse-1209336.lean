import OMAStatements.S_mse_1209336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1209336.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have e1 : Nat.fib (3 * k + 2) = Nat.fib (3 * k) + Nat.fib (3 * k + 1) := Nat.fib_add_two
    have e2 : Nat.fib (3 * k + 1 + 2) = Nat.fib (3 * k + 1) + Nat.fib (3 * k + 1 + 1) := Nat.fib_add_two
    rw [show 3 * (k + 1) = 3 * k + 1 + 2 by ring, e2, show 3 * k + 1 + 1 = 3 * k + 2 by ring, e1]
    obtain ⟨r, hr⟩ := ih
    exact ⟨Nat.fib (3 * k + 1) + r, by omega⟩
