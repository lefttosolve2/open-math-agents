import OMAReductions.R_Erdos32_erdos_32_variants_log_bound_R1

/-! Proof of H1 for Erdos32.erdos_32.variants.log_bound.R1. -/

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_variants_log_bound_R1.H1 := by
  rintro ⟨A, C, N₀, hC1, hcov, hcnt⟩
  refine ⟨A, Filter.eventually_atTop.mpr ⟨N₀, hcov⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C : ℝ) / Real.log 2, Filter.eventually_atTop.mpr ⟨max N₀ 2, fun N hN => ?_⟩⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N)) hpow
    rwa [Real.log_pow] at h1
  have hcnt_r : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ (C : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast hcnt N hNN₀
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogN_pos.le]
  have hL_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog_le
  have hstep : (C : ℝ) * (Nat.log 2 N : ℝ) ≤ ((C : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
    calc (C : ℝ) * (Nat.log 2 N : ℝ)
        ≤ (C : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg C)
      _ = ((C : ℝ) / Real.log 2) * Real.log (N : ℝ) := by ring
  exact le_trans hcnt_r hstep
