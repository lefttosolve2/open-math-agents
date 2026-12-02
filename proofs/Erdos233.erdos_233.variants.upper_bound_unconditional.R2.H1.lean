import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  intro h2
  rcases h2 with ⟨C, N₀, hN₀⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(16 * C : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hbound : ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤ C * N * (Nat.log 2 N) ^ 4 := hN₀ N hN0
  have hboundR : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast hbound
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hpow_le : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpow_leR : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow_le
  have hlog_step : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow_leR
    rwa [Real.log_pow] at h1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hnatlog_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hpow4 : ((Nat.log 2 N : ℕ) : ℝ) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le 4
  have hpow4' : ((Nat.log 2 N : ℕ) : ℝ) ^ 4 ≤ 16 * Real.log (N : ℝ) ^ 4 := by
    calc ((Nat.log 2 N : ℕ) : ℝ) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 := hpow4
      _ = 16 * Real.log (N : ℝ) ^ 4 := by ring
  have hCN_nn : 0 ≤ (C : ℝ) * (N : ℝ) := by positivity
  have hsum_cast : (∑ n ∈ Finset.range N, ((primeGap n : ℝ) ^ 2)) =
      ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) := by
    push_cast; rfl
  have hnorm_lhs : ‖∑ n ∈ Finset.range N, ((primeGap n : ℝ) ^ 2)‖ =
      ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) := by
    rw [hsum_cast]
    exact Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hnorm_rhs : ‖(N : ℝ) * Real.log (N : ℝ) ^ 4‖ = (N : ℝ) * Real.log (N : ℝ) ^ 4 :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_lhs, hnorm_rhs]
  calc ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ)
      ≤ (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := hboundR
    _ ≤ (C : ℝ) * (N : ℝ) * (16 * Real.log (N : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4' hCN_nn
    _ = 16 * (C : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 4) := by ring
