import OMAStatements.S_mse_326105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_326105.main := by
  have aux : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * Nat.factorial i + 1 = Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (k + 1)]
      have e : (k + 1 + 1) * Nat.factorial (k + 1) = (k + 1) * Nat.factorial (k + 1) + Nat.factorial (k + 1) := by ring
      rw [e]
      linarith
  intro n _
  have := aux n
  omega
