import OMAStatements.S_mse_2667176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2667176.main := by
  intro L h0 h1 hrec
  have hL : ∀ n, L n = 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n ∧
      L (n + 1) = 2 * (Nat.fib (n + 2) : ℤ) - Nat.fib (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · norm_num [h0]
      · norm_num [h1, Nat.fib_two]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have f1 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        exact_mod_cast Nat.fib_add_two (n := n + 1)
      have f2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
        exact_mod_cast Nat.fib_add_two (n := n)
      show L (n + 2) = 2 * (Nat.fib (n + 3) : ℤ) - Nat.fib (n + 2)
      rw [hrec n, ih.1, ih.2]
      linear_combination (-2) * f1 + f2
  have hQ : ∀ n, (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have f2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
        exact_mod_cast Nat.fib_add_two (n := n)
      show (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib (n + 2) : ℤ) * Nat.fib (n + 1) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1)
      rw [f2, pow_succ (-1 : ℤ) n]
      linear_combination -ih
  intro k hk
  rw [(hL k).1]
  linear_combination 4 * hQ k
