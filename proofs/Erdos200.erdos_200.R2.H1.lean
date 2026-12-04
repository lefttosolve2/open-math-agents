import OMAReductions.R_Erdos200_erdos_200_R2

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hm_pos : 0 < m := by
    have hpos : (0 : ℝ) < 1 / (c * Real.log 2) := by positivity
    exact Nat.cast_pos.mp (hpos.trans hm)
  have hcm : 1 ≤ c * ((m : ℝ) * Real.log 2) := by
    have h1 := (div_lt_iff₀ (mul_pos hc hlog2)).mp hm
    nlinarith
  obtain ⟨N, hN⟩ := h m hm_pos
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have h2pow : (2 : ℝ) ^ (m * Erdos200.longestPrimeArithmeticProgressions n) ≤ (n : ℝ) := by
    exact_mod_cast hN n hnN
  have hlog_le : Real.log ((2 : ℝ) ^ (m * Erdos200.longestPrimeArithmeticProgressions n)) ≤
      Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h2pow
  rw [Real.log_pow, Nat.cast_mul] at hlog_le
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_nn : (0 : ℝ) ≤ (Erdos200.longestPrimeArithmeticProgressions n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hlog_nn]
  have hm_log_pos : (0 : ℝ) < (m : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hm_pos) hlog2
  have hmul : (Erdos200.longestPrimeArithmeticProgressions n : ℝ) * ((m : ℝ) * Real.log 2) ≤
      Real.log (n : ℝ) := by
    linarith
  have hprod : (Erdos200.longestPrimeArithmeticProgressions n : ℝ) * ((m : ℝ) * Real.log 2) ≤
      (c * Real.log (n : ℝ)) * ((m : ℝ) * Real.log 2) := by
    calc (Erdos200.longestPrimeArithmeticProgressions n : ℝ) * ((m : ℝ) * Real.log 2)
        ≤ Real.log (n : ℝ) := hmul
      _ = 1 * Real.log (n : ℝ) := (one_mul _).symm
      _ ≤ (c * ((m : ℝ) * Real.log 2)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcm hlog_nn
      _ = (c * Real.log (n : ℝ)) * ((m : ℝ) * Real.log 2) := by ring
  exact le_of_mul_le_mul_right hprod hm_log_pos
