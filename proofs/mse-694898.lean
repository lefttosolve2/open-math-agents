import OMAStatements.S_mse_694898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_694898.main := by
  intro x
  induction x with
  | zero => simp
  | succ x ih =>
    rw [show 5 * (x + 1) = 5 * x + 5 by ring, Finset.sum_range_add]
    apply dvd_add ih
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact Dvd.intro (6355 * 2 ^ (4 * (5 * x))) (by ring)
