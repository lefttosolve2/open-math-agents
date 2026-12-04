import OMAReductions.R_oeis_a005432_R1_H2_R1

open Filter OMA.S_oeis_a005432

theorem OMA.solution : OMA.R_oeis_a005432_R1_H2_R1.H1 := by
  intro h b hb
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : (0 : ℝ) < b - Real.log 2 / 16 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log 2 / (16 * (b - Real.log 2 / 16)))
  set k1 := max k 1
  have hk1 : 1 ≤ k1 := le_max_right k 1
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast (by omega : 0 < k1)
  have hk1_gt : Real.log 2 / (16 * (b - Real.log 2 / 16)) < (k1 : ℝ) :=
    lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
  have hfrac : ((k1 + 1 : ℕ) : ℝ) * Real.log 2 / (16 * (k1 : ℝ)) < b := by
    have h1 : Real.log 2 < (k1 : ℝ) * (16 * (b - Real.log 2 / 16)) := by
      exact (div_lt_iff₀ (by positivity)).mp hk1_gt
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  obtain ⟨N, hN⟩ := h k1 hk1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  by_cases ha0 : a n = 0
  · rw [ha0, Nat.cast_zero, Real.log_zero, zero_div]
    linarith
  · have ha_pos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hpow : ((a n : ℝ)) ^ (16 * k1) ≤ (2 : ℝ) ^ ((k1 + 1) * n ^ 2) := by
      exact_mod_cast hN n hnN
    have hlog := Real.log_le_log (pow_pos ha_pos _) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog' : (16 * (k1 : ℝ)) * Real.log (a n : ℝ) ≤ ((k1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * Real.log 2 := by
      push_cast at hlog ⊢
      linarith
    have hdiv : Real.log (a n : ℝ) / (n : ℝ) ^ 2 ≤ ((k1 + 1 : ℕ) : ℝ) * Real.log 2 / (16 * (k1 : ℝ)) := by
      rw [div_le_div_iff₀ hnsq_pos (by positivity)]
      linarith
    exact lt_of_le_of_lt hdiv hfrac
