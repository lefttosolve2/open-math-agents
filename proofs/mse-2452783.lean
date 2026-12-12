import OMAStatements.S_mse_2452783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2452783.main := by
  intro a b c
  have h1 : (a + b) ^ 2 ≤ (a ^ 2 + 1) * (b ^ 2 + 1) := by nlinarith [sq_nonneg (a * b - 1)]
  have h2 : (b + c) ^ 2 ≤ (b ^ 2 + 1) * (c ^ 2 + 1) := by nlinarith [sq_nonneg (b * c - 1)]
  have h3 : (c + a) ^ 2 ≤ (c ^ 2 + 1) * (a ^ 2 + 1) := by nlinarith [sq_nonneg (c * a - 1)]
  have h : ((a + b) * (b + c) * (c + a)) ^ 2 ≤ ((a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1)) ^ 2 := by
    have e1 : ((a + b) * (b + c) * (c + a)) ^ 2 = (a + b) ^ 2 * (b + c) ^ 2 * (c + a) ^ 2 := by ring
    have e2 : ((a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1)) ^ 2 = ((a ^ 2 + 1) * (b ^ 2 + 1)) * ((b ^ 2 + 1) * (c ^ 2 + 1)) * ((c ^ 2 + 1) * (a ^ 2 + 1)) := by ring
    rw [e1, e2]
    exact mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3 (sq_nonneg _) (by positivity)
  exact (abs_le_of_sq_le_sq' h (by positivity)).2
