import OMAStatements.S_mse_516044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_516044.main := by
  have hs : ∀ n : ℕ, 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      ring
  have hc : ∀ n : ℕ, 4 * ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (n * (n + 1)) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      ring
  intro n
  have h4 : 4 * ∑ k ∈ Finset.Icc 1 n, k ^ 3 = 4 * (∑ k ∈ Finset.Icc 1 n, k) ^ 2 := by
    rw [hc, ← hs]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h4
