import OMAStatements.S_mse_1525985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1525985.main := by
  intro x p hx hp
  have hpt : p * (2 * x - 1) = 3 * (x ^ 2 + 1) := by rw [hp, div_mul_cancel₀ _ hx]
  have ht : 0 < (2 * x - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
  have key : (p ^ 2 - 3 * (p + 3)) * (2 * x - 1) ^ 2 = 9 * (x ^ 2 - x - 1) ^ 2 := by
    have e : (p ^ 2 - 3 * (p + 3)) * (2 * x - 1) ^ 2 = (p * (2 * x - 1)) ^ 2 - 3 * (p * (2 * x - 1)) * (2 * x - 1) - 9 * (2 * x - 1) ^ 2 := by ring
    rw [e, hpt]
    ring
  have h0 : 0 ≤ (p ^ 2 - 3 * (p + 3)) * (2 * x - 1) ^ 2 := by
    rw [key]
    positivity
  exact (mul_nonneg_iff_of_pos_right ht).mp h0
