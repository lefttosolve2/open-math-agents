import OMAReductions.R_Erdos859_erdos_859_R1

/-! Proof of H1. -/

open Filter Asymptotics

private lemma partialDensity_divisorSumSet (t N : ℕ) :
    (Erdos859.DivisorSumSet t).partialDensity Set.univ N =
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / (N : ℝ) := by
  classical
  unfold Set.partialDensity
  have h1 : ((Erdos859.DivisorSumSet t ∩ Set.univ) ∩ Set.Iio N) =
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Erdos859.DivisorSumSet, Finset.mem_range, Set.mem_Iio, and_comm]
  have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ((Finset.range N : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Set.mem_Iio]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos859_erdos_859_R1.H1 := by
  rintro ⟨c₁, hc₁, c₂, hc₂, hcauchy, htail⟩
  have hex_dens : ∀ t : ℕ, 1 ≤ t → ∃ l : ℝ, (Erdos859.DivisorSumSet t).HasDensity l := by
    intro t ht
    have hcs : CauchySeq (fun N : ℕ => (Erdos859.DivisorSumSet t).partialDensity Set.univ N) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm1 : 1 ≤ m := by
        have hpos : (0 : ℝ) < 1 / ε := by positivity
        have : (0 : ℝ) < (m : ℝ) := lt_trans hpos hm
        exact_mod_cast (by exact_mod_cast this : 0 < m)
      obtain ⟨N₀, hN₀⟩ := hcauchy t ht m hm1
      refine ⟨max N₀ 1, fun N₁ hN₁ N₂ hN₂ => ?_⟩
      have h1 : N₀ ≤ N₁ := le_trans (le_max_left _ _) hN₁
      have h2 : N₀ ≤ N₂ := le_trans (le_max_left _ _) hN₂
      have h1p : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ 1) hN₁; omega : 0 < N₁)
      have h2p : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by have := le_trans (le_max_right N₀ 1) hN₂; omega : 0 < N₂)
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [partialDensity_divisorSumSet, partialDensity_divisorSumSet, Real.dist_eq]
      set a := ((Finset.range N₁).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card
      set b := ((Finset.range N₂).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card
      obtain ⟨hi1, hi2⟩ := hN₀ N₁ N₂ h1 h2
      have hr1 : ((a : ℝ) * (N₂ : ℝ) - (b : ℝ) * (N₁ : ℝ)) * (m : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
        have : (((a * N₂ : ℤ) * m - (b * N₁ : ℤ) * m : ℤ) : ℝ) ≤ (((N₁ * N₂ : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hi1
        push_cast at this
        linarith
      have hr2 : ((b : ℝ) * (N₁ : ℝ) - (a : ℝ) * (N₂ : ℝ)) * (m : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
        have : (((b * N₁ : ℤ) * m - (a * N₂ : ℤ) * m : ℤ) : ℝ) ≤ (((N₁ * N₂ : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hi2
        push_cast at this
        linarith
      have habs : |(a : ℝ) / (N₁ : ℝ) - (b : ℝ) / (N₂ : ℝ)| ≤ 1 / (m : ℝ) := by
        rw [abs_le]
        have hdiff : (a : ℝ) / (N₁ : ℝ) - (b : ℝ) / (N₂ : ℝ) =
            ((a : ℝ) * (N₂ : ℝ) - (b : ℝ) * (N₁ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)) := by
          field_simp
        rw [hdiff]
        constructor
        · rw [← neg_div, div_le_div_iff₀ hmp (mul_pos h1p h2p)]
          linarith
        · rw [div_le_div_iff₀ (mul_pos h1p h2p) hmp]
          linarith
      have h1m : 1 / (m : ℝ) < ε := by
        rw [div_lt_iff₀ hmp]
        have := (div_lt_iff₀ hε).mp hm
        linarith
      exact lt_of_le_of_lt habs h1m
    exact cauchySeq_tendsto_of_complete hcs
  let d : ℕ → ℝ := fun t => if h : 1 ≤ t then Classical.choose (hex_dens t h) else 0
  have hd_spec : ∀ t : ℕ, 1 ≤ t → (Erdos859.DivisorSumSet t).HasDensity (d t) := by
    intro t ht
    simp only [d, ht, dite_true]
    exact Classical.choose_spec (hex_dens t ht)
  refine ⟨c₁, hc₁, c₂, hc₂, d, fun t ht => hd_spec t ht, ?_⟩
  change (fun t : ℕ => d t - c₁ / Real.log t ^ c₂) =o[atTop] (fun t : ℕ => c₁ / Real.log t ^ c₂)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_ge (max (1 / ε) 1)
  have hm1 : 1 ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  obtain ⟨T₀, hT₀⟩ := htail m hm1
  refine Filter.eventually_atTop.mpr ⟨max T₀ 2, fun t ht => ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
  obtain ⟨N₀, hN₀⟩ := hT₀ t htT₀
  have hlog_pos : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hg_pos : 0 < c₁ / Real.log t ^ c₂ := div_pos hc₁ (Real.rpow_pos_of_pos hlog_pos c₂)
  have htend : Tendsto (fun N : ℕ => |(Erdos859.DivisorSumSet t).partialDensity Set.univ N - c₁ / Real.log t ^ c₂|)
      atTop (nhds |d t - c₁ / Real.log t ^ c₂|) :=
    ((hd_spec t (by omega)).sub_const _).abs
  have hle : |d t - c₁ / Real.log t ^ c₂| ≤ (1 / (m : ℝ)) * (c₁ / Real.log t ^ c₂) := by
    apply le_of_tendsto htend
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    rw [partialDensity_divisorSumSet]
    exact hN₀ N hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hg_pos)]
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmp]
    have := (div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hm)
    linarith
  exact le_trans hle (mul_le_mul_of_nonneg_right h1m (le_of_lt hg_pos))
