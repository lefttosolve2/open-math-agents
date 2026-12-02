import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

/-!
# Proof of Erdos233.erdos_233.variants.upper_bound_unconditional.R2.H1
-/

theorem OMA.solution :
    OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hN₀⟩
  refine Asymptotics.IsBigO.of_bound (16 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hbound : ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2 ≤
      (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast hN₀ N hN0
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_est : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hlog_pow4 : ((Nat.log 2 N : ℕ) : ℝ) ^ 4 ≤ 16 * (Real.log (N : ℝ)) ^ 4 := by
    have h1 : ((Nat.log 2 N : ℕ) : ℝ) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_est 4
    linarith
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_nonneg : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 4 := by positivity
  rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  calc
    ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2
        ≤ (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) ^ 4 := hbound
    _ ≤ (C : ℝ) * (N : ℝ) * (16 * (Real.log (N : ℝ)) ^ 4) := by
        gcongr
    _ = 16 * (C : ℝ) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 4) := by ring
