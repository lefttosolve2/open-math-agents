import OMAStatements.S_mse_2458829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2458829.main := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
  rw [div_lt_iff₀ hε] at hN
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x hx
  have hx0 : 0 ≤ x := hx.1
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < x + n := by linarith
  simp only [Real.dist_eq, zero_sub, abs_neg]
  rw [abs_of_pos (one_div_pos.mpr hpos), div_lt_iff₀ hpos]
  nlinarith [mul_nonneg hε.le hx0, mul_le_mul_of_nonneg_left hnN hε.le]
