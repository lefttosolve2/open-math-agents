import OMAStatements.S_mse_1254285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1254285.main := by
  intro h
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (1 / 2) (by norm_num))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * ((N : ℝ) + 1)) := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have htN : (N : ℝ) * t ≤ 1 / 2 := by
    rw [ht, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hmem : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx := hN N le_rfl (1 - t) hmem
  have hd : dist (0 : ℝ) ((1 - t) ^ N) = (1 - t) ^ N := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg (by linarith) N)]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) N
  rw [← sub_eq_add_neg] at hb
  have hx' : dist (0 : ℝ) ((1 - t) ^ N) < 1 / 2 := hx
  rw [hd] at hx'
  nlinarith
