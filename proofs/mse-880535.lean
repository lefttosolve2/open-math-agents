import OMAStatements.S_mse_880535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_880535.main := by
  intro n x hx
  have hn : (0:ℝ) < n := lt_of_le_of_lt (abs_nonneg x) hx
  have hn0 : (n:ℝ) ≠ 0 := hn.ne'
  have hx2 : x ^ 2 < (n:ℝ) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hlt : x ^ 2 / (n:ℝ) ^ 2 < 1 := (div_lt_one (pow_pos hn 2)).2 hx2
  have key := one_add_mul_le_pow (show (-2:ℝ) ≤ -(x ^ 2 / (n:ℝ) ^ 2) by linarith) n
  have e1 : (1 + x / n) ^ n * (1 - x / n) ^ n = (1 + -(x ^ 2 / (n:ℝ) ^ 2)) ^ n := by
    rw [← mul_pow]
    congr 1
    first | ring | (field_simp; ring) | field_simp
  have e2 : (n:ℝ) * -(x ^ 2 / (n:ℝ) ^ 2) = -(x ^ 2 / n) := by
    first | (field_simp; ring) | field_simp
  rw [e1]
  linarith [key, e2]
