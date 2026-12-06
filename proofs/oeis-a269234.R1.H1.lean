import OMAReductions.R_oeis_a269234_R1

open OMA.S_oeis_a269234

theorem natlog3_le_log (x : ℕ) (hx : x ≠ 0) : ((Nat.log 3 x : ℕ) : ℝ) ≤ Real.log x := by
  have hpow : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 hx
  have hpowR : (3 : ℝ) ^ Nat.log 3 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((3 : ℝ) ^ Nat.log 3 x) ≤ Real.log x :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hk : (0 : ℝ) ≤ (Nat.log 3 x : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem pointwise (n : ℕ) (h : a n < 4 * Nat.log 3 (e n) ^ 2) :
    (a n : ℝ) < 4 * Real.log (e n) ^ 2 := by
  have he : e n ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at h
    omega
  have hle := natlog3_le_log (e n) he
  have hk : (0 : ℝ) ≤ (Nat.log 3 (e n) : ℝ) := Nat.cast_nonneg _
  have hR : (a n : ℝ) < 4 * ((Nat.log 3 (e n) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  have hsq : ((Nat.log 3 (e n) : ℕ) : ℝ) ^ 2 ≤ Real.log (e n) ^ 2 := by
    exact pow_le_pow_left₀ hk hle 2
  linarith

theorem count_le (Q : ℕ → Prop) (N : ℕ) :
    Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ≤ N := by
  have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ⊆ (Finset.Icc 1 N : Set ℕ) := by
    intro n hn
    obtain ⟨h1, h2, _⟩ := hn
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, h2⟩
  calc Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ Q n} ≤ Set.ncard (Finset.Icc 1 N : Set ℕ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = N := by rw [Set.ncard_coe_finset]; simp

theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h
  unfold AlmostAlways at h ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro N
    beta_reduce
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} := by
      intro n hn
      exact ⟨hn.1, hn.2.1, pointwise n hn.2.2⟩
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2}.Finite :=
      (Set.finite_Iic N).subset (fun n hn => hn.2.1)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
  · intro N
    beta_reduce
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · rw [div_le_one (Nat.cast_pos.mpr hpos)]
      exact Nat.cast_le.mpr (count_le _ N)
