import OMAStatements.S_mse_1916505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1916505.main := by
  have h : ∀ m : ℕ, 3 * ∑ i ∈ Finset.Icc 1 m, i * (i + 1) = m * (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  intro n
  rw [← h n]
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm
