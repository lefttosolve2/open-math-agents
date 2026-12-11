import OMAStatements.S_mse_64860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_64860.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (1 + 1 / (n : ℝ)) * (1 + -(1 / ((n : ℝ) + 1) ^ 2)) = 1 + 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  have hle : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / ((n : ℝ) + 1) ^ 2) by linarith) n
  have hy0 : (1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * -(1 / ((n : ℝ) + 1) ^ 2)) = 1 + 1 / ((n : ℝ) + 1) ^ 3 := by
    field_simp
    ring
  have hy : 1 < (1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * -(1 / ((n : ℝ) + 1) ^ 2)) := by
    rw [hy0]
    have : 0 < 1 / ((n : ℝ) + 1) ^ 3 := by positivity
    linarith
  show (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)
  calc (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / (n : ℝ)) ^ n * ((1 + 1 / ((n : ℝ) + 1)) * (1 + (n : ℝ) * -(1 / ((n : ℝ) + 1) ^ 2))) :=
        lt_mul_of_one_lt_right (by positivity) hy
    _ ≤ (1 + 1 / (n : ℝ)) ^ n * ((1 + 1 / ((n : ℝ) + 1)) * (1 + -(1 / ((n : ℝ) + 1) ^ 2)) ^ n) := by gcongr
    _ = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
        rw [pow_succ, ← hc, mul_pow]
        ring
