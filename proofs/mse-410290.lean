import OMAStatements.S_mse_410290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_410290.main := by
  have h : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, k * Nat.factorial k) + 1 = Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_right_comm, ih, Nat.factorial_succ (n + 1)]
      ring
  intro n
  have := h n
  omega
