import OMAReductions.R_Erdos234_erdos_234_R1

-- Credit: @Oceanswave
/-! Rational-sandwich completeness and continuity synthesis bridge
(`Erdos234.erdos_234.R1.H1`). -/

open Real Set Filter
open scoped NNReal Topology Classical

private noncomputable def D (t : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < t)).card : ℝ) / (N : ℝ)

private lemma D_mono {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (N : ℕ) : D t₁ N ≤ D t₂ N := by
  unfold D
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hsub :
      (Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < t₁) ⊆
      (Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < t₂) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans_le h⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma partialDensity_eq_D (c : ℝ≥0) (N : ℕ) :
    ({n : ℕ | (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ)} : Set ℕ).partialDensity Set.univ N =
      D (c : ℝ) N := by
  unfold Set.partialDensity D
  have h1 : (({n : ℕ | (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ)} ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ))).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

theorem OMA.solution : OMA.R_Erdos234_erdos_234_R1.H1 := by
  rintro ⟨hRat, hWin⟩
  have hRat_conv : ∀ q : ℚ, 0 ≤ q → ∃ L : ℝ, Tendsto (fun N : ℕ => D (q : ℝ) N) atTop (𝓝 L) := by
    intro q hq
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set k : ℕ := max 1 (⌈2 / ε⌉₊ + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_lt : 1 / (k : ℝ) < ε := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
      have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h3 : 1 / ε < (k : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hk_pos]
      linarith
    obtain ⟨N0, hN0⟩ := hRat q hq k hk1
    refine ⟨N0, fun M hM N hN => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN0 M hM N hN) hk_lt
  have hReal_conv : ∀ c : ℝ≥0, ∃ L : ℝ, Tendsto (fun N : ℕ => D (c : ℝ) N) atTop (𝓝 L) := by
    intro c
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set k : ℕ := max 1 (⌈4 / ε⌉₊ + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_lt : 1 / (k : ℝ) < ε / 3 := by
      have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈4 / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
      have h34 : 3 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h3 : 3 / ε < (k : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hk_pos]
      linarith
    obtain ⟨m, hm1, N1, hN1⟩ := hWin c k hk1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hinv_m : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    -- Choose rationals q1, q2 with max 0 (c - 1/m) ≤ q1 ≤ c ≤ q2 ≤ c + 1/m
    have hex_q1 : ∃ q1 : ℚ, 0 ≤ q1 ∧ max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (q1 : ℝ) ∧ (q1 : ℝ) ≤ (c : ℝ) := by
      by_cases hc0 : (c : ℝ) = 0
      · refine ⟨0, le_rfl, ?_, ?_⟩
        · rw [hc0]; simp
        · rw [hc0]; simp
      · have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_ne c.2 (Ne.symm hc0)
        have hlt : max 0 ((c : ℝ) - 1 / (m : ℝ)) < (c : ℝ) := max_lt hc_pos (by linarith)
        obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn hlt
        have hq1_nn : (0 : ℚ) ≤ q1 := by
          have : (0 : ℝ) ≤ (q1 : ℝ) := (le_max_left _ _).trans hq1_lo.le
          exact_mod_cast this
        exact ⟨q1, hq1_nn, hq1_lo.le, hq1_hi.le⟩
    obtain ⟨q1, hq1_nn, hq1_lo, hq1_le_c⟩ := hex_q1
    obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show (c : ℝ) < (c : ℝ) + 1 / (m : ℝ) by linarith)
    have hq2_nn : (0 : ℚ) ≤ q2 := by
      have : (0 : ℝ) ≤ (q2 : ℝ) := c.2.trans hq2_lo.le
      exact_mod_cast this
    obtain ⟨L1, hL1⟩ := hRat_conv q1 hq1_nn
    obtain ⟨L2, hL2⟩ := hRat_conv q2 hq2_nn
    have hL1_ev := Metric.tendsto_atTop.mp hL1 (ε / 6) (by linarith)
    have hL2_ev := Metric.tendsto_atTop.mp hL2 (ε / 6) (by linarith)
    obtain ⟨N2, hN2⟩ := hL1_ev
    obtain ⟨N3, hN3⟩ := hL2_ev
    have hL_diff : L2 - L1 ≤ 1 / (k : ℝ) := by
      refine le_of_tendsto (hL2.sub hL1) ?_
      filter_upwards [eventually_ge_atTop N1] with N hN
      have h1 : D (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ D (q1 : ℝ) N := D_mono hq1_lo N
      have h2' : D (q2 : ℝ) N ≤ D ((c : ℝ) + 1 / (m : ℝ)) N := D_mono hq2_hi.le N
      have h3 : D ((c : ℝ) + 1 / (m : ℝ)) N - D (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ 1 / (k : ℝ) :=
        hN1 N hN
      linarith
    refine ⟨max N1 (max N2 N3), fun M hM N hN => ?_⟩
    have hM2 : N2 ≤ M := ((le_max_left _ _).trans (le_max_right N1 _)).trans hM
    have hM3 : N3 ≤ M := ((le_max_right _ _).trans (le_max_right N1 _)).trans hM
    have hN2' : N2 ≤ N := ((le_max_left _ _).trans (le_max_right N1 _)).trans hN
    have hN3' : N3 ≤ N := ((le_max_right _ _).trans (le_max_right N1 _)).trans hN
    have hM_q1 : |D (q1 : ℝ) M - L1| < ε / 6 := by simpa [Real.dist_eq] using hN2 M hM2
    have hM_q2 : |D (q2 : ℝ) M - L2| < ε / 6 := by simpa [Real.dist_eq] using hN3 M hM3
    have hN_q1 : |D (q1 : ℝ) N - L1| < ε / 6 := by simpa [Real.dist_eq] using hN2 N hN2'
    have hN_q2 : |D (q2 : ℝ) N - L2| < ε / 6 := by simpa [Real.dist_eq] using hN3 N hN3'
    have hM_sand : D (q1 : ℝ) M ≤ D (c : ℝ) M ∧ D (c : ℝ) M ≤ D (q2 : ℝ) M :=
      ⟨D_mono hq1_le_c M, D_mono hq2_lo.le M⟩
    have hN_sand : D (q1 : ℝ) N ≤ D (c : ℝ) N ∧ D (c : ℝ) N ≤ D (q2 : ℝ) N :=
      ⟨D_mono hq1_le_c N, D_mono hq2_lo.le N⟩
    rw [abs_lt] at hM_q1 hM_q2 hN_q1 hN_q2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let f : ℝ≥0 → ℝ := fun c => Classical.choose (hReal_conv c)
  have hf_tend : ∀ c : ℝ≥0, Tendsto (fun N : ℕ => D (c : ℝ) N) atTop (𝓝 (f c)) :=
    fun c => Classical.choose_spec (hReal_conv c)
  refine ⟨f, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro c ε hε
    set k : ℕ := max 1 (⌈2 / ε⌉₊ + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_lt : 1 / (k : ℝ) < ε := by
      have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
      have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h3 : 1 / ε < (k : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hk_pos]
      linarith
    obtain ⟨m, hm1, N0, hN0⟩ := hWin c k hk1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine ⟨1 / (m : ℝ), by positivity, fun c' hc' => ?_⟩
    have hdist_r : |(c' : ℝ) - (c : ℝ)| < 1 / (m : ℝ) := by
      simpa [NNReal.dist_eq, Real.dist_eq] using hc'
    rw [abs_lt] at hdist_r
    have hc'_lo : max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (c' : ℝ) := max_le c'.2 (by linarith)
    have hc'_hi : (c' : ℝ) ≤ (c : ℝ) + 1 / (m : ℝ) := by linarith
    have hc_lo : max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (c : ℝ) := max_le c.2 (by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity])
    have hc_hi : (c : ℝ) ≤ (c : ℝ) + 1 / (m : ℝ) := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
    have hlim_le : |f c' - f c| ≤ 1 / (k : ℝ) := by
      refine le_of_tendsto ((hf_tend c').sub (hf_tend c)).abs ?_
      filter_upwards [eventually_ge_atTop N0] with N hN
      have h1 : D (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ D (c' : ℝ) N := D_mono hc'_lo N
      have h2' : D (c' : ℝ) N ≤ D ((c : ℝ) + 1 / (m : ℝ)) N := D_mono hc'_hi N
      have h3 : D (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ D (c : ℝ) N := D_mono hc_lo N
      have h4 : D (c : ℝ) N ≤ D ((c : ℝ) + 1 / (m : ℝ)) N := D_mono hc_hi N
      have hwin : D ((c : ℝ) + 1 / (m : ℝ)) N - D (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ 1 / (k : ℝ) :=
        hN0 N hN
      rw [abs_le]
      constructor <;> linarith
    rw [Real.dist_eq]
    exact hlim_le.trans_lt hk_lt
  · intro c
    unfold HasDensity
    simp_rw [partialDensity_eq_D]
    exact hf_tend c
