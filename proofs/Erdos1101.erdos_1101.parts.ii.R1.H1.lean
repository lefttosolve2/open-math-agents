import OMAReductions.R_Erdos1101_erdos_1101_parts_ii_R1

-- Credit: @Oceanswave
/-! Subexponential `(u n) ^ k ≤ 2 ^ n` logarithm bound, `summable_of_sum_range_le`, and `ε = 1 / m`
bridge (`Erdos1101.erdos_1101.parts.ii.R1.H1`). -/

open Nat Filter

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact lt_trans (by norm_num) Real.exp_one_gt_d9

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_ii_R1.H1 := by
  rintro ⟨u, hstep, hcop, ⟨C, hsum⟩, hgap, hsubexp⟩
  have hu_mono : StrictMono u := strictMono_nat_of_lt_succ hstep
  have hu_summable : Summable (fun n => 1 / (u n : ℝ)) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum
  refine ⟨u, ⟨hu_mono, hcop, hu_summable, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨X, hX⟩ := hgap (m + 1) (by omega)
    rw [eventually_atTop]
    refine ⟨X, fun x hx k hk => ?_⟩
    have hlt := hX x hx k hk
    have hinv : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by simpa [Nat.cast_add, Nat.cast_one] using hm.le
    have hprod_nn : 0 ≤ (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ := by
      refine inv_nonneg.mpr (tprod_nonneg fun i => ?_)
      rcases eq_or_ne (u i) 0 with h0 | hne
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast (by omega : 1 ≤ u i)
        have hdiv : 1 / (u i : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
    have ht_nn : (0 : ℝ) ≤ (Erdos1101.t u x : ℝ) := by positivity
    have hfac_nn : 0 ≤ (Erdos1101.t u x : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ :=
      mul_nonneg ht_nn hprod_nn
    have hle : (1 + 1 / ((m + 1 : ℕ) : ℝ)) * (Erdos1101.t u x : ℝ) *
        (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ ≤
        (1 + ε) * (Erdos1101.t u x : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ := by
      nlinarith
    exact lt_of_lt_of_le hlt hle
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    obtain ⟨N, hN⟩ := hsubexp (k + 1) (by omega)
    rw [eventually_atTop]
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hu_pos : 1 ≤ u n := le_trans hn1 (hu_mono.id_le n)
    have hpow_r : (u n : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast hN n hnN
    have hlog_le : ((k + 1 : ℕ) : ℝ) * Real.log (u n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < u n)) _) hpow_r
      rwa [Real.log_pow, Real.log_pow] at h1
    have hlog_nn : 0 ≤ Real.log (u n : ℝ) := Real.log_nonneg (by exact_mod_cast hu_pos)
    have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hle_n : ((k + 1 : ℕ) : ℝ) * Real.log (u n : ℝ) ≤ (n : ℝ) := by nlinarith
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiv : Real.log (u n : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (n : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]
      linarith
    have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ c := by simpa [Nat.cast_add, Nat.cast_one] using hk.le
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hn_nn]
    nlinarith
