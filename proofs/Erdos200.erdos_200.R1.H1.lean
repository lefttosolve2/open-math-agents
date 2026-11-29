import OMAReductions.R_Erdos200_erdos_200_R1

-- Credit: @Oceanswave
/-! AP-difference positivity, `sSup`-elimination, and exponential-lifting bridge
(`Erdos200.erdos_200.R1.H1`). -/

open Filter Real

private lemma ap_diff_pos_of_two_le {k a d : ℕ} {s : Set ℕ}
    (hk : 2 ≤ k) (hap : s.IsAPOfLengthWith (k : ℕ∞) a d) : 0 < d := by
  by_contra hd0
  have hd : d = 0 := by omega
  obtain ⟨hcard, heq⟩ := hap
  have hsub : s ⊆ ({a} : Set ℕ) := by
    intro x hx
    rw [heq] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp [hd]
  have hle : ENat.card s ≤ ENat.card ({a} : Set ℕ) :=
    ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
  rw [hcard] at hle
  simp only [ENat.card_coe_set_eq, Set.encard_singleton] at hle
  have : k ≤ 1 := by exact_mod_cast hle
  omega

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := max 1 ⌈1 / (c * Real.log 2)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_bound : 1 / ((K : ℝ) * Real.log 2) ≤ c := by
    have h1 : 1 / (c * Real.log 2) ≤ (⌈1 / (c * Real.log 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈1 / (c * Real.log 2)⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 : 1 / (c * Real.log 2) ≤ (K : ℝ) := h1.trans h2'
    rw [div_le_iff₀ (mul_pos hc hlog2_pos)] at h3
    rw [div_le_iff₀ (mul_pos hK_pos hlog2_pos)]
    linarith
  obtain ⟨N0, hN0⟩ := h2 K hK1
  set N : ℕ := max N0 (max 3 ⌈Real.exp (1 / c)⌉₊)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := ((le_max_left _ _).trans (le_max_right N0 _)).trans hn
  have hn_exp : Real.exp (1 / c) ≤ (n : ℝ) := by
    have h1 : ⌈Real.exp (1 / c)⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right N0 _)).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hone_le_clog : 1 ≤ c * Real.log (n : ℝ) := by
    have h1 : 1 / c ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hn_exp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ hc] at h1
    linarith
  have hL_le : (Erdos200.longestPrimeArithmeticProgressions n : ℝ) ≤ c * Real.log (n : ℝ) := by
    have hfloor_le : Erdos200.longestPrimeArithmeticProgressions n ≤ ⌊c * Real.log (n : ℝ)⌋₊ := by
      unfold Erdos200.longestPrimeArithmeticProgressions
      refine csSup_le ?_ ?_
      · refine ⟨0, ∅, Set.empty_subset _, ⟨0, 0, ?_⟩, fun _ h => h.elim⟩
        simp [Set.IsAPOfLengthWith]
      · rintro k ⟨s, hsub, hap, hprime⟩
        refine Nat.le_floor ?_
        by_cases hk2 : 2 ≤ k
        · obtain ⟨a, d, hapw⟩ := hap
          have hd : 0 < d := ap_diff_pos_of_two_le hk2 hapw
          have hterms : ∀ i < k, a + i * d ≤ n ∧ (a + i * d).Prime := by
            intro i hi
            have hmem : a + i * d ∈ s := by
              rw [hapw.2]
              exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
            exact ⟨(hsub hmem).2, hprime _ hmem⟩
          have hpow : 2 ^ (K * k) ≤ n := hN0 n hnN0 a d k hd hterms
          have hpow_r : ((2 : ℝ) ^ (K * k)) ≤ (n : ℝ) := by exact_mod_cast hpow
          have hlog_le : ((K * k : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K * k)) hpow_r
            rwa [Real.log_pow] at this
          have hlog_le' : (k : ℝ) * ((K : ℝ) * Real.log 2) ≤ Real.log (n : ℝ) := by
            push_cast at hlog_le
            linarith
          have hk_div : (k : ℝ) ≤ Real.log (n : ℝ) / ((K : ℝ) * Real.log 2) := by
            rw [le_div_iff₀ (mul_pos hK_pos hlog2_pos)]
            exact hlog_le'
          calc (k : ℝ)
              ≤ Real.log (n : ℝ) / ((K : ℝ) * Real.log 2) := hk_div
            _ = (1 / ((K : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by ring
            _ ≤ c * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hK_bound hlogn_pos.le
        · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
          exact hk1.trans hone_le_clog
    exact (by exact_mod_cast hfloor_le : (Erdos200.longestPrimeArithmeticProgressions n : ℝ) ≤
      (⌊c * Real.log (n : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (mul_nonneg hc.le hlogn_pos.le))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogn_pos.le]
  exact hL_le
