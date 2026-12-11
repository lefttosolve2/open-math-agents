import OMAStatements.S_mse_1773501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1773501.main := by
  intro n _
  have h : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (3 * m), (3 * i + 2) = 3 * m * (9 * m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith [ih]
  rw [← h n]
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm
