import OMAStatements.S_mse_1829393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1829393.main := by
  have aux : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) + 1 = Nat.fib (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_right_comm, ih]
      have e : Nat.fib (2 * m + 1 + 2) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 1 + 1) := Nat.fib_add_two
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, e, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  intro n
  have := aux n
  omega
