import OMAReductions.R_Erdos200_erdos_200_R2

-- Step Erdos200.erdos_200.R2.H1: hypothesis H1 of reduction Erdos200.erdos_200.R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2.H1 := by
  intro hyp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 0 < K := by exact_mod_cast hKpos
  obtain ⟨N, hN⟩ := hyp K hK1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hpow := hN n hnN
  set L := Erdos200.longestPrimeArithmeticProgressions n with hLdef
  have hpowR : (2 : ℝ) ^ (K * L) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : ((K * L : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  push_cast at hlog
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1R
  have hcK : 1 < c * K * Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)] at hK
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  show ‖(L : ℝ)‖ ≤ c * ‖Real.log n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg hlogn]
  nlinarith
