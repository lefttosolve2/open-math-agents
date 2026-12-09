import OMAStatements.S_mse_4282403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4282403.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  push_cast
  have hb : 2 * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
    have hinv : (0 : ℝ) ≤ 1 / n := by positivity
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / n by linarith) n
    have e1 : (1 : ℝ) + n * (1 / n) = 2 := by field_simp; ring
    have e2 : ((1 : ℝ) + 1 / n) ^ n * (n : ℝ) ^ n = ((n : ℝ) + 1) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e1] at h
    rw [← e2]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have r1 : (4 : ℝ) ^ (2 * (n + 1) + 1) = 4 ^ (2 * n + 1) * 16 := by ring
  have r2 : ((n : ℝ) + 1) ^ (2 * (n + 1)) = (((n : ℝ) + 1) ^ n) ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
  have r3 : (n : ℝ) ^ (2 * n) = ((n : ℝ) ^ n) ^ 2 := by ring
  rw [r1, r2, r3]
  have hX : 0 ≤ (n : ℝ) ^ n := by positivity
  have hZ : 0 < (4 : ℝ) ^ (2 * n + 1) := by positivity
  have h4 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hsq : 4 * ((n : ℝ) ^ n) ^ 2 ≤ (((n : ℝ) + 1) ^ n) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hb
    nlinarith
  have h16 : 16 * ((n : ℝ) ^ n) ^ 2 ≤ (((n : ℝ) + 1) ^ n) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) ^ n)]
  nlinarith [mul_le_mul_of_nonneg_left h16 hZ.le]
