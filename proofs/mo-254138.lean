import OMAStatements.S_mo_254138
import Mathlib

-- Induction on n using 2 * max d 0 = |d| + d for each increment d.

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have h : 2 * max (x (n + 1) - x n) 0 = |x (n + 1) - x n| + (x (n + 1) - x n) := by
      rcases le_total (x (n + 1) - x n) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    rw [h]
    ring
