import OMAStatements.S_mse_2452983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2452983.main := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hNε : 2 < (N : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hN
    linarith
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x hx
  obtain ⟨hx0, hx1⟩ := hx
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : 2 < (n : ℝ) * ε := by nlinarith
  have hy : 0 ≤ 1 - x / 2 := by linarith
  have hb1 : 1 + (n : ℝ) * (x / 2) ≤ (1 + x / 2) ^ n := one_add_mul_le_pow (by linarith) n
  have hb2 : ((1 - x / 2) * (1 + x / 2)) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at hb2
  have hp : 0 ≤ (1 - x / 2) ^ n := pow_nonneg hy n
  have hb3 : (1 - x / 2) ^ n * (1 + (n : ℝ) * (x / 2)) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hb1 hp) hb2
  have hv : 0 ≤ x * (1 - x / 2) ^ n := mul_nonneg hx0 hp
  have hk : (n : ℝ) * (x * (1 - x / 2) ^ n) ≤ 2 := by nlinarith
  have hnpos : (0 : ℝ) < n := by nlinarith
  show dist (0 : ℝ) (x * (1 - x / 2) ^ n) < ε
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hv]
  nlinarith
