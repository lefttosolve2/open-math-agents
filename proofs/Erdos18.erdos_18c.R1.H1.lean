import OMAReductions.R_Erdos18_erdos_18c_R1

-- Credit: @Oceanswave
/-! `practicalH` elimination and `Nat.log 2 n` vs `Real.log n` comparison bridge
(`Erdos18.erdos_18c.R1.H1`). -/

open Filter

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem OMA.solution : OMA.R_Erdos18_erdos_18c_R1.H1 := by
  rintro ⟨k, N, hN⟩
  refine ⟨((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N (3 ^ (2 ^ k + 1)), fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ^ (2 ^ k + 1) ≤ n := (le_max_right _ _).trans hn
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by positivity) hn3
  have hIcc_ne : (Finset.Icc 1 n.factorial).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.factorial_pos n⟩⟩
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n.factorial) hIcc_ne
    (fun m => sInf {r | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = r ∧ m ∈ subsetSums D})
  rw [Finset.mem_Icc] at hm_mem
  obtain ⟨B, hBdvd, hBsum, hBcard⟩ := hN n hnN m hm_mem.1 hm_mem.2
  have hB_div : B ⊆ n.factorial.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨hBdvd d hd, Nat.factorial_ne_zero n⟩
  have hB_sub : m ∈ subsetSums B := ⟨B, Set.Subset.rfl, hBsum.symm⟩
  have hle_B : Erdos18.practicalH n.factorial ≤ (Nat.log 2 n) ^ k := by
    have h1 : Erdos18.practicalH n.factorial ≤ B.card := by
      change Finset.sup (Finset.Icc 1 n.factorial) _ ≤ B.card
      rw [hm_eq]
      exact Nat.sInf_le ⟨B, hB_div, rfl, hB_sub⟩
    exact h1.trans hBcard
  have hpow2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn_pos_nat.ne'
  have hlog_nat : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow2
    rwa [Real.log_pow] at h
  have hnat_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have hhalf := half_lt_log_two
    have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := by positivity
    nlinarith
  have hpow3 : (3 : ℝ) ^ (2 ^ k + 1) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3 : ((2 ^ k + 1 : ℕ) : ℝ) * Real.log 3 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) hpow3
    rwa [Real.log_pow] at h
  have h2k_lt_log : (2 : ℝ) ^ k < Real.log n := by
    have h1 := one_lt_log_three
    have hcast : ((2 ^ k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k + 1 := by push_cast; ring
    rw [hcast] at hlog3
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hlog_pos : 0 < Real.log n := lt_trans (by positivity) h2k_lt_log
  have hcast_h : (Erdos18.practicalH n.factorial : ℝ) ≤ ((Nat.log 2 n : ℝ)) ^ k := by
    exact_mod_cast hle_B
  have hstep1 : ((Nat.log 2 n : ℝ)) ^ k ≤ (2 * Real.log n) ^ k :=
    pow_le_pow_left₀ (by positivity) hnat_le k
  have hstep2 : (2 * Real.log n) ^ k < (Real.log n) ^ (k + 1) := by
    rw [mul_pow, pow_succ']
    exact mul_lt_mul_of_pos_right h2k_lt_log (pow_pos hlog_pos k)
  rw [Real.rpow_natCast]
  exact lt_of_le_of_lt (hcast_h.trans hstep1) hstep2
