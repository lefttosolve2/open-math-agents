import OMAStatements.S_arxiv_2610_35760

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := by
  intro ℓ L hℓ hlL σ _ hsupp h hh hh2
  set δ := ℓ * h with hδ
  have hδpos : 0 < δ := mul_pos hℓ hh
  set N := ⌊(L - ℓ) / δ⌋₊ + 1 with hN
  set I : Fin N → Set ℝ := fun j => Set.Ico (ℓ + (j : ℕ) * δ) (ℓ + ((j : ℕ) + 1) * δ) with hI
  have hcover : Set.Icc ℓ L ⊆ ⋃ j, I j := by
    intro a ha
    have hx0 : 0 ≤ (a - ℓ) / δ := div_nonneg (by linarith [ha.1]) hδpos.le
    have hj : ⌊(a - ℓ) / δ⌋₊ < N := by
      rw [hN, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [ha.2]) hδpos.le)
    refine Set.mem_iUnion.mpr ⟨⟨_, hj⟩, ?_⟩
    simp only [hI, Set.mem_Ico]
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((a - ℓ) / δ)
    rw [le_div_iff₀ hδpos] at h1
    rw [div_lt_iff₀ hδpos] at h2
    constructor <;> linarith
  have hbound : ∀ j, ∀ a ∈ I j, σ (I j) ≤ σ (Set.Icc (a * (1 - h)) L) := by
    intro j a ha
    rw [← measure_inter_conull hsupp]
    apply measure_mono
    intro x hx
    simp only [hI, Set.mem_Ico] at ha
    have hx1 := hx.1
    simp only [hI, Set.mem_Ico] at hx1
    refine ⟨?_, hx.2.2⟩
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hla : ℓ ≤ a := by have := mul_nonneg hj0 hδpos.le; linarith [ha.1]
    have : ℓ * h ≤ a * h := mul_le_mul_of_nonneg_right hla hh.le
    have e1 : a * (1 - h) = a - a * h := by ring
    have e2 : (((j : ℕ) : ℝ) + 1) * δ = ((j : ℕ) : ℝ) * δ + δ := by ring
    rw [e1]
    rw [e2] at ha
    linarith [ha.2, hx1.1]
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    apply measure_mono_null (t := (Set.Icc ℓ L)ᶜ ∪ ⋃ j, ⋃ (_ : σ (I j) = 0), I j)
    · intro a ha
      simp only [Set.mem_setOf_eq, not_lt, nonpos_iff_eq_zero] at ha
      by_cases hac : a ∈ Set.Icc ℓ L
      · right
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hac)
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨?_, hj⟩⟩
        have := hbound j a hj
        rw [ha] at this
        exact nonpos_iff_eq_zero.mp this
      · left; exact hac
    · exact measure_union_null hsupp (measure_iUnion_null fun j => measure_iUnion_null fun h0 => h0)
  · have hmeas : MeasurableSet (⋃ j, I j) := MeasurableSet.iUnion fun j => measurableSet_Ico
    have hcompl : σ (⋃ j, I j)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hcover) hsupp
    rw [← lintegral_add_compl _ hmeas, setLIntegral_measure_zero _ _ hcompl, add_zero]
    calc ∫⁻ a in ⋃ j, I j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
        ≤ ∑' j, ∫⁻ a in I j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ := lintegral_iUnion_le _ _
      _ ≤ ∑' _j : Fin N, (1 : ENNReal) := by
        apply ENNReal.tsum_le_tsum
        intro j
        calc ∫⁻ a in I j, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
            ≤ ∫⁻ _a in I j, (σ (I j))⁻¹ ∂σ := by
              apply setLIntegral_mono measurable_const
              intro a ha
              rw [one_div]
              exact ENNReal.inv_le_inv.mpr (hbound j a ha)
          _ = (σ (I j))⁻¹ * σ (I j) := setLIntegral_const _ _
          _ ≤ 1 := by
              by_cases h0 : σ (I j) = 0
              · rw [h0, mul_zero]; exact zero_le_one
              · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
      _ = N := by simp
      _ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        have hx0 : 0 ≤ (L - ℓ) / δ := div_nonneg (by linarith) hδpos.le
        have := Nat.floor_le hx0
        push_cast [hN]
        have e : 2 * L / ℓ / h = 2 * L / δ := by rw [hδ, div_div]
        rw [e]
        have : (L - ℓ) / δ + 1 ≤ 2 * L / δ := by
          rw [div_add_one hδpos.ne', div_le_div_iff_of_pos_right hδpos, hδ]
          nlinarith
        linarith
