import OMAReductions.R_erdos_84_R2
import Mathlib

-- READY step erdos-84.R2.H1 | PR 117131 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_erdos_84_R2.H1 := by
  rintro ⟨H1, H2⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    filter_upwards [H1 k] with n hn
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hn' : ((k : ℝ) + 1) * (OMA.S_erdos_84.numCycleSets n : ℝ) < 2 ^ n := by exact_mod_cast hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h2]
    have hk' : 1 < ε * k := by
      rw [div_lt_iff₀ hε] at hk; linarith
    have hf0 : (0 : ℝ) ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) := by positivity
    nlinarith
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [H2 ⌈b⌉₊] with n hn
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 2 ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simp
    have hn' : ((⌈b⌉₊ : ℝ)) ^ 2 * 2 ^ n ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) ^ 2 := by exact_mod_cast hn
    rw [le_div_iff₀ hp]
    have hle : (⌈b⌉₊ : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
      rw [mul_pow, hsq]; exact hn'
    calc b * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (⌈b⌉₊ : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil b) hp.le
      _ ≤ _ := hle
