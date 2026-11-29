import OMAReductions.R_Erdos234_erdos_234_R1

-- Step Erdos234.erdos_234.R1.H1
-- Credit: @xor2k

open Real Set Filter Topology
open scoped NNReal Classical

private noncomputable def dens (x : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < x)).card : ℝ) / (N : ℝ)

private lemma dens_mono {x y : ℝ} (hxy : x ≤ y) (N : ℕ) : dens x N ≤ dens y N := by
  unfold dens
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast Finset.card_le_card fun n hn => by
    obtain ⟨hr, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr, lt_of_lt_of_le hlt hxy⟩

private lemma partialDensity_eq_dens (c : ℝ≥0) (N : ℕ) :
    Set.partialDensity {n : ℕ | (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ)} Set.univ N =
      dens (c : ℝ) N := by
  unfold Set.partialDensity dens
  have h1 : ({n : ℕ | (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ)} ∩ Set.univ) ∩ Set.Iio N =
      (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ))) : Set ℕ) := by
    ext n
    simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = (Finset.range N : Set ℕ) := by
    ext n; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos234_erdos_234_R1.H1 := by
  rintro ⟨hrat, hwin⟩
  have hcauchy : ∀ c : ℝ≥0, CauchySeq (fun N : ℕ => dens (c : ℝ) N) := by
    intro c
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk_lt⟩ := exists_nat_gt (3 / ε)
    have hk_pos : 1 ≤ k := by
      have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_lt
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < k)
    have hk_inv : 1 / (k : ℝ) < ε / 3 := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : 3 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_lt
      rw [div_lt_div_iff₀ hkR (by norm_num : (0 : ℝ) < 3)]
      linarith
    obtain ⟨m, hm_pos, N1, hN1⟩ := hwin c k hk_pos
    have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (c : ℝ) hm_inv_pos)
    have hq_nn : (0 : ℚ) ≤ q := by
      have h1 : (0 : ℝ) ≤ (q : ℝ) := le_trans c.2 (le_of_lt hq_gt)
      exact_mod_cast h1
    obtain ⟨N2, hN2⟩ := hrat q hq_nn k hk_pos
    refine ⟨max N1 N2, fun M hM N hN => ?_⟩
    have hM1 : N1 ≤ M := le_trans (le_max_left _ _) hM
    have hM2 : N2 ≤ M := le_trans (le_max_right _ _) hM
    have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
    have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
    have hc_ge_low : max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (c : ℝ) :=
      max_le c.2 (by linarith)
    have hdiff_M : |dens (c : ℝ) M - dens (q : ℝ) M| ≤ 1 / (k : ℝ) := by
      have h1 : dens (c : ℝ) M ≤ dens (q : ℝ) M := dens_mono (le_of_lt hq_gt) M
      have h2 : dens (q : ℝ) M ≤ dens ((c : ℝ) + 1 / (m : ℝ)) M := dens_mono (le_of_lt hq_lt) M
      have h3 : dens (max 0 ((c : ℝ) - 1 / (m : ℝ))) M ≤ dens (c : ℝ) M := dens_mono hc_ge_low M
      have h4 : dens ((c : ℝ) + 1 / (m : ℝ)) M - dens (max 0 ((c : ℝ) - 1 / (m : ℝ))) M ≤ 1 / (k : ℝ) :=
        hN1 M hM1
      rw [abs_le]
      constructor <;> linarith
    have hdiff_N : |dens (q : ℝ) N - dens (c : ℝ) N| ≤ 1 / (k : ℝ) := by
      have h1 : dens (c : ℝ) N ≤ dens (q : ℝ) N := dens_mono (le_of_lt hq_gt) N
      have h2 : dens (q : ℝ) N ≤ dens ((c : ℝ) + 1 / (m : ℝ)) N := dens_mono (le_of_lt hq_lt) N
      have h3 : dens (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ dens (c : ℝ) N := dens_mono hc_ge_low N
      have h4 : dens ((c : ℝ) + 1 / (m : ℝ)) N - dens (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ 1 / (k : ℝ) :=
        hN1 N hN1'
      rw [abs_le]
      constructor <;> linarith
    have hdiff_q : |dens (q : ℝ) M - dens (q : ℝ) N| ≤ 1 / (k : ℝ) := hN2 M hM2 N hN2'
    rw [Real.dist_eq]
    have htri : |dens (c : ℝ) M - dens (c : ℝ) N| ≤
        |dens (c : ℝ) M - dens (q : ℝ) M| + |dens (q : ℝ) M - dens (q : ℝ) N| +
        |dens (q : ℝ) N - dens (c : ℝ) N| := by
      calc |dens (c : ℝ) M - dens (c : ℝ) N|
          = |(dens (c : ℝ) M - dens (q : ℝ) M) + ((dens (q : ℝ) M - dens (q : ℝ) N) +
              (dens (q : ℝ) N - dens (c : ℝ) N))| := by ring_nf
        _ ≤ |dens (c : ℝ) M - dens (q : ℝ) M| +
              |(dens (q : ℝ) M - dens (q : ℝ) N) + (dens (q : ℝ) N - dens (c : ℝ) N)| :=
            abs_add_le _ _
        _ ≤ |dens (c : ℝ) M - dens (q : ℝ) M| +
              (|dens (q : ℝ) M - dens (q : ℝ) N| + |dens (q : ℝ) N - dens (c : ℝ) N|) := by
            gcongr; exact abs_add_le _ _
        _ = _ := by ring
    linarith
  have hex : ∀ c : ℝ≥0, ∃ l : ℝ, Tendsto (fun N : ℕ => dens (c : ℝ) N) atTop (𝓝 l) :=
    fun c => cauchySeq_tendsto_of_complete (hcauchy c)
  choose f hf using hex
  refine ⟨f, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro c ε hε
    obtain ⟨k, hk_lt⟩ := exists_nat_gt (1 / ε)
    have hk_pos : 1 ≤ k := by
      have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_lt
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < k)
    have hk_inv : 1 / (k : ℝ) < ε := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_lt_iff₀ hkR]
      have := (div_lt_iff₀ hε).mp hk_lt
      linarith
    obtain ⟨m, hm_pos, N0, hN0⟩ := hwin c k hk_pos
    have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    refine ⟨1 / (m : ℝ), hm_inv_pos, fun c' hc' => ?_⟩
    have hc'_abs : |(c' : ℝ) - (c : ℝ)| < 1 / (m : ℝ) := by
      simpa [NNReal.dist_eq, Real.dist_eq] using hc'
    have hc'_low : max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (c' : ℝ) :=
      max_le c'.2 (by linarith [(abs_lt.mp hc'_abs).1])
    have hc'_high : (c' : ℝ) ≤ (c : ℝ) + 1 / (m : ℝ) := by
      linarith [(abs_lt.mp hc'_abs).2]
    have hc_low : max 0 ((c : ℝ) - 1 / (m : ℝ)) ≤ (c : ℝ) := max_le c.2 (by linarith)
    have hc_high : (c : ℝ) ≤ (c : ℝ) + 1 / (m : ℝ) := by linarith
    have hev_diff : ∀ᶠ N : ℕ in atTop, |dens (c' : ℝ) N - dens (c : ℝ) N| ≤ 1 / (k : ℝ) := by
      filter_upwards [eventually_ge_atTop N0] with N hN
      have h1 := dens_mono hc'_low N
      have h2 := dens_mono hc'_high N
      have h3 := dens_mono hc_low N
      have h4 := dens_mono hc_high N
      have h5 : dens ((c : ℝ) + 1 / (m : ℝ)) N - dens (max 0 ((c : ℝ) - 1 / (m : ℝ))) N ≤ 1 / (k : ℝ) :=
        hN0 N hN
      rw [abs_le]
      constructor <;> linarith
    have hlim_diff : Tendsto (fun N : ℕ => |dens (c' : ℝ) N - dens (c : ℝ) N|) atTop (𝓝 |f c' - f c|) :=
      ((hf c').sub (hf c)).abs
    have hle : |f c' - f c| ≤ 1 / (k : ℝ) := le_of_tendsto hlim_diff hev_diff
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hle hk_inv
  · intro c
    unfold HasDensity
    have hfun : (fun N : ℕ => Set.partialDensity {n : ℕ | (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ)} Set.univ N) =
        fun N : ℕ => dens (c : ℝ) N := by
      ext N; exact partialDensity_eq_dens c N
    simpa only [hfun] using hf c
