import OMAStatements.S_mse_411302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_411302.main := by
  have hS : ∀ m : ℕ, 2 * ∑ i ∈ Finset.Icc 1 m, (i : ℤ) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), mul_add, ih]
      push_cast
      ring
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), ih, Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    have h2 := hS k
    push_cast
    rw [pow_succ (-1 : ℤ) (k + 1)]
    linear_combination (-1 : ℤ) ^ (k + 1) * h2
