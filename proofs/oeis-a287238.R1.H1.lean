import OMAReductions.R_oeis_a287238_R1

open OMA.S_oeis_a287238

theorem OMA.solution : OMA.R_oeis_a287238_R1.H1 := by
  rintro ⟨k, hk, C, N, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), max N 3, ?_⟩
  intro n hn hNn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hNn
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hNn
  have hnat : preimageCount n ≤ C * Nat.log 3 n ^ k := h n hn hnN
  have hreal : (preimageCount n : ℝ) ≤ (C : ℝ) * (Nat.log 3 n : ℝ) ^ k := by
    exact_mod_cast hnat
  have hpow : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp)
  have hlog_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (Nat.log 3 n : ℝ) ≤ (Nat.log 3 n : ℝ) * Real.log 3 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3
    have h2 : (Nat.log 3 n : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ Nat.log 3 n) := by
      rw [Real.log_pow]
    have h3 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    linarith
  have hpow_le : (Nat.log 3 n : ℝ) ^ k ≤ Real.log (n : ℝ) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le k
  have hmul : (C : ℝ) * (Nat.log 3 n : ℝ) ^ k ≤ (C : ℝ) * Real.log (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  rw [Real.rpow_natCast]
  exact le_trans hreal hmul
