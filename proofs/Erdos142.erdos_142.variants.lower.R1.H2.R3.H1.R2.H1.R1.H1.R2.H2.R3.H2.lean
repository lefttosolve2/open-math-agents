import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

/-! Transfer the Erdős 142 estimate from dyadic endpoints to all large inputs. -/

open Erdos142 Filter Real

private lemma extremal_mono (k : ℕ) {M N : ℕ} (h : M ≤ N) : r k M ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup'
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · rintro _ ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), hfree, rfl⟩

/-- The next dyadic endpoint is at most twice N and its index is at least log N. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hdyadic
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hdyadic
  refine eventually_atTop.mpr ⟨2 ^ J, fun N hN => ?_⟩
  let j := Nat.log 2 N
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ J) hN
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hlo : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hhi : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hloR : (2 : ℝ) ^ (j + 1) ≤ 2 * (N : ℝ) := by
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast hlo
  have hlog : log (N : ℝ) ≤ (j + 1 : ℕ) := by
    calc
      log (N : ℝ) ≤ log ((2 : ℝ) ^ (j + 1)) :=
        log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hhi.le)
      _ = ((j + 1 : ℕ) : ℝ) * log 2 := log_pow ..
      _ ≤ ((j + 1 : ℕ) : ℝ) * 1 := by
        gcongr
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = _ := mul_one _
  have hpow : log (N : ℝ) ^ ε ≤ (((j + 1 : ℕ) : ℝ)) ^ ε :=
    rpow_le_rpow (log_nonneg (by exact_mod_cast hNpos)) hlog hε.le
  calc
    (r k N : ℝ) ≤ (r k (2 ^ (j + 1)) : ℝ) := by exact_mod_cast extremal_mono k hhi.le
    _ ≤ (2 : ℝ) ^ (j + 1) * exp (-c * (((j + 1 : ℕ) : ℝ)) ^ ε) :=
      hJ _ (hj.trans (Nat.le_succ j))
    _ ≤ 2 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
      apply mul_le_mul hloR (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le)
