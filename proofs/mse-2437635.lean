import OMAStatements.S_mse_2437635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2437635.main := by
  have g : ∀ n : ℕ, 2 * ∑ r ∈ Finset.Icc 1 n, r = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← ih]
    have k2 : 2 * (∑ r ∈ Finset.Icc 1 m, r) * (m + 1) = m * (m + 1) * (m + 1) := by rw [g m]
    nlinarith [k2]
