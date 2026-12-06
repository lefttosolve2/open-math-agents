import OMAStatements.S_mo_254138
import Mathlib

/-!
Induction on n. For each increment d, 2 max d 0 = |d| + d, and the increments telescope to
x n - x 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have h : 2 * max (x (n + 1) - x n) 0 = |x (n + 1) - x n| + (x (n + 1) - x n) := by
      rcases le_total (x (n + 1) - x n) 0 with hd | hd
      · rw [max_eq_right hd, abs_of_nonpos hd]
        ring
      · rw [max_eq_left hd, abs_of_nonneg hd]
        ring
    linarith
