import OMAStatements.S_mse_1698097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1698097.main := by
  have aux : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * Nat.factorial i + 1 = Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_right_comm, ih, Nat.factorial_succ (m + 1)]
      ring
  intro n _
  have := aux n
  omega
