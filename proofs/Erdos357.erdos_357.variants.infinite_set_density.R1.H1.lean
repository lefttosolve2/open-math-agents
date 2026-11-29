import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R1

/-!
# Proof of `OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1.H1`

Shows that `HasDistinctSums A` implies `0 < A i` for all `i` and distinctness
of all nonempty `Finset.Ico u v` sums, and proves that superlinear growth
`∀ M, ∃ K, ∀ k ≥ K, M * k ≤ A k` of a strictly increasing sequence `A : ℕ → ℕ`
implies `(Set.range A).HasDensity 0`.
-/

private lemma ordConnected_ico (u v : ℕ) :
    ((Finset.Ico u v : Finset ℕ) : Set ℕ).OrdConnected := by
  rw [Finset.coe_Ico]
  exact Set.ordConnected_Ico

private lemma pos_of_hasDistinctSums (A : ℕ → ℕ) (hDS : Erdos357.HasDistinctSums A) :
    ∀ i : ℕ, 0 < A i := by
  intro i
  by_contra h
  have h0 : A i = 0 := by omega
  have hempty : (∅ : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp [Set.ordConnected_empty]
  have hsing : ({i} : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp [Set.ordConnected_singleton]
  have hsum : (∑ x ∈ (∅ : Finset ℕ), A x) = ∑ x ∈ ({i} : Finset ℕ), A x := by
    simp [h0]
  have heq : (∅ : Finset ℕ) = {i} := hDS hempty hsing hsum
  exact Finset.empty_ne_singleton i heq

private lemma ico_inj_of_hasDistinctSums (A : ℕ → ℕ) (hDS : Erdos357.HasDistinctSums A)
    (u₁ v₁ u₂ v₂ : ℕ) (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    (hsum : (∑ i ∈ Finset.Ico u₁ v₁, A i) = ∑ i ∈ Finset.Ico u₂ v₂, A i) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq : Finset.Ico u₁ v₁ = Finset.Ico u₂ v₂ :=
    hDS (ordConnected_ico u₁ v₁) (ordConnected_ico u₂ v₂) hsum
  have hmem₁ : u₁ ∈ Finset.Ico u₂ v₂ := heq ▸ Finset.mem_Ico.mpr ⟨le_rfl, h₁⟩
  have hmem₂ : u₂ ∈ Finset.Ico u₁ v₁ := heq.symm ▸ Finset.mem_Ico.mpr ⟨le_rfl, h₂⟩
  have hu : u₁ = u₂ := le_antisymm (Finset.mem_Ico.mp hmem₂).1 (Finset.mem_Ico.mp hmem₁).1
  have hmem₃ : v₁ - 1 ∈ Finset.Ico u₂ v₂ := by
    rw [← heq, Finset.mem_Ico]; omega
  have hmem₄ : v₂ - 1 ∈ Finset.Ico u₁ v₁ := by
    rw [heq, Finset.mem_Ico]; omega
  have hv : v₁ = v₂ := by
    have h3 := (Finset.mem_Ico.mp hmem₃).2
    have h4 := (Finset.mem_Ico.mp hmem₄).2
    omega
  exact ⟨hu, hv⟩

private lemma range_inter_Iio_ncard_le (A : ℕ → ℕ) (hA : StrictMono A) (b c : ℕ)
    (hc : b ≤ A c) : (Set.range A ∩ Set.Iio b).ncard ≤ c := by
  have hsub : Set.range A ∩ Set.Iio b ⊆ A '' Set.Iio c := by
    rintro _ ⟨⟨k, rfl⟩, hkb⟩
    refine ⟨k, ?_, rfl⟩
    show k < c
    by_contra hge
    have hle : c ≤ k := Nat.le_of_not_lt hge
    have : b ≤ A k := hc.trans (hA.monotone hle)
    exact not_lt_of_ge this hkb
  calc
    (Set.range A ∩ Set.Iio b).ncard ≤ (A '' Set.Iio c).ncard :=
      Set.ncard_le_ncard hsub ((Set.finite_Iio c).image A)
    _ ≤ (Set.Iio c).ncard := Set.ncard_image_le (Set.finite_Iio c)
    _ = c := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1.H1 := by
  intro hH2 A hA hDS
  have hgrow := hH2 A hA (pos_of_hasDistinctSums A hDS) (ico_inj_of_hasDistinctSums A hDS)
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM
    linarith [div_pos one_pos hε]
  obtain ⟨K, hK⟩ := hgrow (2 * M)
  refine ⟨max 1 (2 * M * (K + 1)), fun b hb => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hIio : (Set.Iio b).ncard = b := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [hIio]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 1 ≤ b := le_trans (le_max_left _ _) hb
      exact_mod_cast this
    have hb_ge : 2 * M * (K + 1) ≤ b := le_trans (le_max_right _ _) hb
    set c : ℕ := b / (2 * M) + 1
    have hc_ge_K : K ≤ c := by
      have : K + 1 ≤ b / (2 * M) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        linarith
      omega
    have hbc : b ≤ A c := by
      have h1 : 2 * M * c ≤ A c := hK c hc_ge_K
      have h2 : b < 2 * M * c := by
        have hdm := Nat.div_add_mod b (2 * M)
        have hmod := Nat.mod_lt b (show 0 < 2 * M by omega)
        have hmul : 2 * M * c = 2 * M * (b / (2 * M)) + 2 * M := by
          simp only [c]; ring
        omega
      omega
    have hcard : (Set.range A ∩ Set.Iio b).ncard ≤ c :=
      range_inter_Iio_ncard_le A hA b c hbc
    have h2c : M * c ≤ b := by
      have hdiv : 2 * M * (b / (2 * M)) ≤ b := Nat.mul_div_le b (2 * M)
      have hMle : 2 * M ≤ b := by
        have : 2 * M * 1 ≤ 2 * M * (K + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hc2 : 2 * (M * c) = 2 * M * (b / (2 * M)) + 2 * M := by
        simp only [c]; ring
      omega
    have hcard_mul : (M : ℝ) * ((Set.range A ∩ Set.Iio b).ncard : ℝ) ≤ (b : ℝ) := by
      have hnat : M * (Set.range A ∩ Set.Iio b).ncard ≤ b :=
        le_trans (Nat.mul_le_mul_left M hcard) h2c
      exact_mod_cast hnat
    have hdiv_le : ((Set.range A ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ hb_pos (by exact_mod_cast hMpos)]
      linarith
    have hinv_lt : (1 : ℝ) / (M : ℝ) < ε := by
      rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
      have := (div_lt_iff₀ hε).mp hM
      linarith
    linarith
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
