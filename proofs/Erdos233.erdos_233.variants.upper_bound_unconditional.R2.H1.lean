import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

/-!
# Proof of `Erdos233.erdos_233.variants.upper_bound_unconditional.R2.H1`

Given naturals `C, N₀` such that `∑_{n < N} (primeGap n)^2 ≤ C * N * (Nat.log 2 N)^4` for all
`N ≥ N₀`, we deduce the real `IsBigO` bound with constant `16 * C`. For every `N ≥ max N₀ 2`,
`2 ^ Nat.log 2 N ≤ N` gives `(Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N`, and since
`1 / 2 < Real.log 2`, `(Nat.log 2 N : ℝ) ≤ 2 * Real.log N`, so `(Nat.log 2 N : ℝ)^4 ≤ 16 * (Real.log N)^4`.
-/

theorem OMA.solution :
    OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(16 * C : ℝ), ?_⟩
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_lt : Real.exp (1 / 2) < 2 := by
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_lt
    rwa [Real.log_exp] at hlog
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hsum : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by
    exact_mod_cast hC N hN₀
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow4 : (Nat.log 2 N : ℝ) ^ 4 ≤ 16 * (Real.log (N : ℝ)) ^ 4 := by
    have h1 : (Nat.log 2 N : ℝ) ^ 4 ≤ (2 * Real.log (N : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le 4
    linarith [show (2 * Real.log (N : ℝ)) ^ 4 = 16 * (Real.log (N : ℝ)) ^ 4 by ring]
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2
        = ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := hsum
    _ ≤ (C : ℝ) * (N : ℝ) * (16 * (Real.log (N : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = (16 * (C : ℝ)) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 4) := by ring
