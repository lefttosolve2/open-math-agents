import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

open Filter Real Asymptotics

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  intro h
  obtain ⟨C, N₀, hN⟩ := h
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound ((C : ℝ) / (Real.log 2) ^ 4) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hge
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 2) hge
  have hN2 : 2 ≤ N := le_trans (le_max_right N₀ 2) hge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rwa [Real.log_pow] at h1
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hpow4 : (Nat.log 2 N : ℝ) ^ 4 ≤ (Real.log (N : ℝ) / Real.log 2) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le 4
  have hsumR : (∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2) ≤
      (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by
    have h1 : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by exact_mod_cast hN N hN0
    simpa [Nat.cast_sum] using h1
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hlogN_nonneg 4))]
  calc
    (∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2)
        ≤ (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := hsumR
    _ ≤ (C : ℝ) * (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) ^ 4 := by
          gcongr
    _ = (C : ℝ) / (Real.log 2) ^ 4 * ((N : ℝ) * (Real.log (N : ℝ)) ^ 4) := by
          rw [div_pow]
          ring
