import OMAStatements.S_mse_1843128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1843128.main := by
  intro n _
  have key : ∀ n : ℕ, Nat.fib n < 2 ^ n ∧ Nat.fib (n + 1) < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have p2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
      have a1 := ih.1
      have a2 := ih.2
      rw [p1] at a2
      rw [e, p2]
      linarith
  exact (key n).1
