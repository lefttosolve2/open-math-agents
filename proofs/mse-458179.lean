import OMAStatements.S_mse_458179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_458179.main := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
    have h2 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h1]; simp
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    push_cast
    ring
