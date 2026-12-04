import OMAStatements.S_mse_572842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_572842.main := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hNε : 1 < (N : ℝ) * ε ^ 2 := by
    rw [div_lt_iff₀ hε2] at hN
    linarith
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : 1 < (n : ℝ) * ε ^ 2 := by nlinarith
  have hnpos : (0 : ℝ) < n := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hden : 0 < 1 + (n : ℝ) * x ^ 2 := by positivity
  show dist (0 : ℝ) (x / (1 + (n : ℝ) * x ^ 2)) < ε
  rw [dist_zero_left, Real.norm_eq_abs, abs_div, abs_of_pos hden, div_lt_iff₀ hden, ← sq_abs x]
  nlinarith [sq_nonneg (2 * (n : ℝ) * ε * |x| - 1), mul_pos hnpos hε, abs_nonneg x]
