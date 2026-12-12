import OMAStatements.S_mse_2386804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2386804.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · decide
    · decide
    · show Even (Nat.fib (n + 3)) ↔ 3 ∣ n + 3
      have e1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      have e2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have h3 : Nat.fib (n + 3) = 2 * Nat.fib (n + 1) + Nat.fib n := by omega
      have hd : 3 ∣ n + 3 ↔ 3 ∣ n := by omega
      rw [h3, hd, ← ih n (by omega)]
      simp [Nat.even_add, even_two_mul]
