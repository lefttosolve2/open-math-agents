import OMAStatements.S_mo_486561

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_486561

private lemma measurableSet_ne_standardBorel {S : Type} [MeasurableSpace S]
    [StandardBorelSpace S] :
    MeasurableSet {q : S × S | q.1 ≠ q.2} := by
  have he := measurableEmbedding_embeddingReal S
  have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 ≠ q.2} :=
    (isClosed_diagonal (X := ℝ)).isOpen_compl.measurableSet
  have hpre : {q : S × S | q.1 ≠ q.2} =
      (fun q : S × S => (embeddingReal S q.1, embeddingReal S q.2)) ⁻¹' {q : ℝ × ℝ | q.1 ≠ q.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, he.injective.eq_iff]
  rw [hpre]
  exact hdiag.preimage ((he.measurable.comp measurable_fst).prodMk (he.measurable.comp measurable_snd))

private lemma measurableSet_graph_ne {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] {F : W → S} (hF : Measurable F) :
    MeasurableSet {p : W × S | p.2 ≠ F p.1} := by
  have hpre : {p : W × S | p.2 ≠ F p.1} =
      (fun p : W × S => (p.2, F p.1)) ⁻¹' {q : S × S | q.1 ≠ q.2} := rfl
  rw [hpre]
  exact measurableSet_ne_standardBorel.preimage
    (measurable_snd.prodMk (hF.comp measurable_fst))

private lemma ae_prod_ne_zero {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S]
    (ν : Measure W) [SFinite ν]
    (κ₁ κ₂ : Kernel W S) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h : (ν ⊗ₘ Kernel.prod κ₁ κ₂) {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
    ∀ᵐ w ∂ν, ((κ₁ w).prod (κ₂ w)) {q : S × S | q.1 ≠ q.2} = 0 := by
  have hS : MeasurableSet {q : S × S | q.1 ≠ q.2} := measurableSet_ne_standardBorel
  have hWS : MeasurableSet {p : W × (S × S) | p.2.1 ≠ p.2.2} :=
    hS.preimage measurable_snd
  rw [Measure.compProd_apply hWS] at h
  have hpre_eq : ∀ w : W,
      Prod.mk w ⁻¹' {p : W × (S × S) | p.2.1 ≠ p.2.2} = {q : S × S | q.1 ≠ q.2} :=
    fun _ => rfl
  simp_rw [hpre_eq] at h
  have hmeas : Measurable (fun w : W => (Kernel.prod κ₁ κ₂) w {q : S × S | q.1 ≠ q.2}) :=
    Kernel.measurable_coe (Kernel.prod κ₁ κ₂) hS
  have hae := (lintegral_eq_zero_iff hmeas).mp h
  filter_upwards [hae] with w hw
  rw [Kernel.prod_apply] at hw
  exact hw

private lemma eq_and_zero_or_one_of_prod_ne_zero {S : Type} [MeasurableSpace S]
    (ρ₁ ρ₂ : Measure S) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : (ρ₁.prod ρ₂) {q : S × S | q.1 ≠ q.2} = 0) :
    ρ₁ = ρ₂ ∧ ∀ A : Set S, MeasurableSet A → ρ₁ A = 0 ∨ ρ₁ A = 1 := by
  have hkey : ∀ A : Set S, MeasurableSet A → ρ₁ A = ρ₂ A ∧ (ρ₁ A = 0 ∨ ρ₁ A = 1) := by
    intro A hA
    have hsub1 : A ×ˢ Aᶜ ⊆ {q : S × S | q.1 ≠ q.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hy (hxy ▸ hx)
    have hsub2 : Aᶜ ×ˢ A ⊆ {q : S × S | q.1 ≠ q.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hx (hxy.symm ▸ hy)
    have h12 : ρ₁ A * ρ₂ Aᶜ = 0 := by
      rw [← Measure.prod_prod]
      exact le_antisymm ((measure_mono hsub1).trans h.le) zero_le
    have h21 : ρ₁ Aᶜ * ρ₂ A = 0 := by
      rw [← Measure.prod_prod]
      exact le_antisymm ((measure_mono hsub2).trans h.le) zero_le
    rcases mul_eq_zero.mp h12 with h1 | h2c
    · rcases mul_eq_zero.mp h21 with h1c | h2
      · exfalso
        have hsum : ρ₁ A + ρ₁ Aᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hA.compl, Set.union_compl_self, measure_univ]
        rw [h1, h1c, zero_add] at hsum
        exact zero_ne_one hsum
      · exact ⟨h1.trans h2.symm, Or.inl h1⟩
    · have h2 : ρ₂ A = 1 := by
        have hsum : ρ₂ A + ρ₂ Aᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hA.compl, Set.union_compl_self, measure_univ]
        simpa [h2c] using hsum
      rcases mul_eq_zero.mp h21 with h1c | h2z
      · have h1 : ρ₁ A = 1 := by
          have hsum : ρ₁ A + ρ₁ Aᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hA.compl, Set.union_compl_self, measure_univ]
          simpa [h1c] using hsum
        exact ⟨h1.trans h2.symm, Or.inr h1⟩
      · exfalso
        exact one_ne_zero (h2.symm.trans h2z)
  refine ⟨Measure.ext fun A hA => (hkey A hA).1, fun A hA => (hkey A hA).2⟩

private noncomputable def realMedian (ρ : Measure ℝ) : ℝ :=
  sInf {r : ℝ | (1 : ENNReal) / 2 ≤ ρ (Set.Iic r)}

private lemma realMedian_nonempty (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    {r : ℝ | (1 : ENNReal) / 2 ≤ ρ (Set.Iic r)}.Nonempty := by
  have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have hmono : Monotone (fun n : ℕ => Set.Iic (n : ℝ)) :=
    fun m n hmn => Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
  have htend : Filter.Tendsto (fun n : ℕ => ρ (Set.Iic (n : ℝ))) Filter.atTop
      (nhds (ρ (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hunion, measure_univ] at htend
  have hlt : (1 : ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hev := htend.eventually (lt_mem_nhds hlt)
  rcases hev.exists with ⟨n, hn⟩
  exact ⟨(n : ℝ), hn.le⟩

private lemma realMedian_bddBelow (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    BddBelow {r : ℝ | (1 : ENNReal) / 2 ≤ ρ (Set.Iic r)} := by
  have hinter : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    rcases exists_nat_gt (-x) with ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  have hanti : Antitone (fun n : ℕ => Set.Iic (-(n : ℝ))) :=
    fun m n hmn => Set.Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hmn))
  have htend : Filter.Tendsto (fun n : ℕ => ρ (Set.Iic (-(n : ℝ)))) Filter.atTop
      (nhds (ρ (⋂ n : ℕ, Set.Iic (-(n : ℝ))))) :=
    tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet) hanti
      ⟨0, measure_ne_top ρ _⟩
  rw [hinter, measure_empty] at htend
  have hpos : (0 : ENNReal) < (1 : ENNReal) / 2 := ENNReal.div_pos one_ne_zero (by norm_num)
  have hev := htend.eventually (gt_mem_nhds hpos)
  rcases hev.exists with ⟨n, hn⟩
  refine ⟨-(n : ℝ), fun r hr => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : ρ (Set.Iic r) ≤ ρ (Set.Iic (-(n : ℝ))) :=
    measure_mono (Set.Iic_subset_Iic.mpr hlt.le)
  exact not_lt_of_ge (hr.trans hle) hn

private lemma realMedian_lt_iff (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (r : ℝ) :
    realMedian ρ < r ↔ ∃ q : ℚ, (q : ℝ) < r ∧ (1 : ENNReal) / 2 ≤ ρ (Set.Iic (q : ℝ)) := by
  constructor
  · intro hlt
    rw [realMedian, csInf_lt_iff (realMedian_bddBelow ρ) (realMedian_nonempty ρ)] at hlt
    rcases hlt with ⟨x, hx, hxr⟩
    rcases exists_rat_btwn hxr with ⟨q, hxq, hqr⟩
    exact ⟨q, hqr, hx.trans (measure_mono (Set.Iic_subset_Iic.mpr hxq.le))⟩
  · rintro ⟨q, hqr, hq⟩
    exact (csInf_le (realMedian_bddBelow ρ) hq).trans_lt hqr

private lemma real_zero_one_eq_dirac (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h01 : ∀ s : Set ℝ, MeasurableSet s → ρ s = 0 ∨ ρ s = 1) :
    ρ = Measure.dirac (realMedian ρ) := by
  set t := realMedian ρ
  have hhalf_lt : (1 : ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hzero_lt : (0 : ENNReal) < (1 : ENNReal) / 2 := ENNReal.div_pos one_ne_zero (by norm_num)
  have hlt_zero : ∀ r : ℝ, r < t → ρ (Set.Iic r) = 0 := by
    intro r hr
    rcases h01 (Set.Iic r) measurableSet_Iic with h0 | h1
    · exact h0
    · exfalso
      have hge : (1 : ENNReal) / 2 ≤ ρ (Set.Iic r) := h1.symm ▸ hhalf_lt.le
      exact not_le_of_gt hr (csInf_le (realMedian_bddBelow ρ) hge)
  have hgt_one : ∀ r : ℝ, t < r → ρ (Set.Iic r) = 1 := by
    intro r hr
    rcases (realMedian_lt_iff ρ r).mp hr with ⟨q, hqr, hq⟩
    have hge : (1 : ENNReal) / 2 ≤ ρ (Set.Iic r) :=
      hq.trans (measure_mono (Set.Iic_subset_Iic.mpr hqr.le))
    rcases h01 (Set.Iic r) measurableSet_Iic with h0 | h1
    · exfalso
      rw [h0] at hge
      exact not_lt_of_ge hge hzero_lt
    · exact h1
  have hIio : ρ (Set.Iio t) = 0 := by
    have hunion : (⋃ n : ℕ, Set.Iic (t - 1 / ((n : ℝ) + 1))) = Set.Iio t := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        rcases exists_nat_one_div_lt (sub_pos.mpr hx) with ⟨n, hn⟩
        exact ⟨n, by linarith⟩
    rw [← hunion]
    refine measure_iUnion_null fun n => hlt_zero _ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hIic : ρ (Set.Iic t) = 1 := by
    have hinter : (⋂ n : ℕ, Set.Iic (t + 1 / ((n : ℝ) + 1))) = Set.Iic t := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic]
      constructor
      · intro hx
        by_contra hgt
        push Not at hgt
        rcases exists_nat_one_div_lt (sub_pos.mpr hgt) with ⟨n, hn⟩
        linarith [hx n]
      · intro hx n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hanti : Antitone (fun n : ℕ => Set.Iic (t + 1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.mpr ?_
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have htend : Filter.Tendsto (fun n : ℕ => ρ (Set.Iic (t + 1 / ((n : ℝ) + 1)))) Filter.atTop
        (nhds (ρ (⋂ n : ℕ, Set.Iic (t + 1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet) hanti
        ⟨0, measure_ne_top ρ _⟩
    rw [hinter] at htend
    have hconst : (fun n : ℕ => ρ (Set.Iic (t + 1 / ((n : ℝ) + 1)))) = fun _ => (1 : ENNReal) := by
      ext n
      refine hgt_one _ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hsingle : ρ {t} = 1 := by
    have hdecomp : Set.Iic t = Set.Iio t ∪ {t} := (Set.Iio_union_right (a := t)).symm
    have hdisj : Disjoint (Set.Iio t) {t} := Set.disjoint_singleton_right.mpr (lt_irrefl t)
    have hadd : ρ (Set.Iic t) = ρ (Set.Iio t) + ρ {t} := by
      rw [hdecomp, measure_union hdisj (measurableSet_singleton t)]
    simpa [hIic, hIio] using hadd.symm
  have hcompl : ρ ({t}ᶜ) = 0 := by
    have hsum : ρ {t} + ρ ({t}ᶜ) = 1 := by
      rw [← measure_union disjoint_compl_right (measurableSet_singleton t).compl,
        Set.union_compl_self, measure_univ]
    rw [hsingle] at hsum
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)
  refine Measure.ext fun s hs => ?_
  rw [Measure.dirac_apply' t hs]
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht]
    change ρ s = 1
    refine le_antisymm (by rw [← measure_univ (μ := ρ)]; exact measure_mono (Set.subset_univ s)) ?_
    rw [← hsingle]
    exact measure_mono (Set.singleton_subset_iff.mpr ht)
  · rw [Set.indicator_of_notMem ht]
    refine le_antisymm ?_ zero_le
    rw [← hcompl]
    exact measure_mono (Set.subset_compl_singleton_iff.mpr ht)

private lemma measurable_realMedian_map {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] (κ : Kernel W S) [IsMarkovKernel κ] :
    Measurable (fun w : W => realMedian ((κ w).map (embeddingReal S))) := by
  have he := measurableEmbedding_embeddingReal S
  refine measurable_of_Iio fun r => ?_
  have hset : (fun w : W => realMedian ((κ w).map (embeddingReal S))) ⁻¹' Set.Iio r =
      ⋃ q : {q : ℚ // (q : ℝ) < r},
        {w : W | (1 : ENNReal) / 2 ≤ κ w (embeddingReal S ⁻¹' Set.Iic (q.1 : ℝ))} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    have hprob : IsProbabilityMeasure ((κ w).map (embeddingReal S)) :=
      Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    rw [realMedian_lt_iff ((κ w).map (embeddingReal S)) r]
    constructor
    · rintro ⟨q, hqr, hq⟩
      rw [Measure.map_apply he.measurable measurableSet_Iic] at hq
      exact ⟨q, hqr, hq⟩
    · rintro ⟨q, hqr, hq⟩
      refine ⟨q, hqr, ?_⟩
      rwa [Measure.map_apply he.measurable measurableSet_Iic]
  rw [hset]
  refine MeasurableSet.iUnion fun q => ?_
  have hmeas_w : Measurable (fun w : W => κ w (embeddingReal S ⁻¹' Set.Iic (q.1 : ℝ))) :=
    Kernel.measurable_coe κ (measurableSet_Iic.preimage he.measurable)
  exact measurableSet_Ici.preimage hmeas_w

open Classical in
private noncomputable def retractEmbeddingReal (S : Type) [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] : ℝ → S :=
  fun r => if hr : r ∈ Set.range (embeddingReal S) then hr.choose else Classical.arbitrary S

private lemma measurable_retractEmbeddingReal (S : Type) [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] :
    Measurable (retractEmbeddingReal S) := by
  have he := measurableEmbedding_embeddingReal S
  intro A hA
  classical
  have hpre : retractEmbeddingReal S ⁻¹' A =
      (embeddingReal S '' A) ∪
        (if Classical.arbitrary S ∈ A then (Set.range (embeddingReal S))ᶜ else ∅) := by
    ext r
    simp only [Set.mem_preimage, retractEmbeddingReal, Set.mem_union]
    by_cases hr : r ∈ Set.range (embeddingReal S)
    · rw [dif_pos hr]
      have hnot : r ∉ (if Classical.arbitrary S ∈ A then (Set.range (embeddingReal S))ᶜ else ∅) := by
        split_ifs <;> simp [hr]
      simp only [hnot, or_false, Set.mem_image]
      constructor
      · intro hmem
        exact ⟨hr.choose, hmem, hr.choose_spec⟩
      · rintro ⟨s, hs, hsr⟩
        have heq : hr.choose = s := he.injective (hr.choose_spec.trans hsr.symm)
        rwa [heq]
    · rw [dif_neg hr]
      have hnot : r ∉ embeddingReal S '' A := fun ⟨s, _, hsr⟩ => hr ⟨s, hsr⟩
      simp only [hnot, false_or]
      split_ifs with h0
      · simp [hr, h0]
      · simp [h0]
  rw [hpre]
  refine (he.measurableSet_image.mpr hA).union ?_
  split_ifs
  · exact he.measurableSet_range.compl
  · exact MeasurableSet.empty

private lemma strong_existence_standardBorel {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    (μ : Measure (W × S)) [IsProbabilityMeasure μ]
    (huniq : (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
      {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
    ∃ F : W → S, Measurable F ∧
      μ {p : W × S | p.2 ≠ F p.1} = 0 ∧
      μ = μ.fst.map (fun w => (w, F w)) ∧
      (∀ F' : W → S, Measurable F' →
        μ = μ.fst.map (fun w => (w, F' w)) → F' =ᵐ[μ.fst] F) := by
  have he := measurableEmbedding_embeddingReal S
  set t : W → ℝ := fun w => realMedian ((μ.condKernel w).map (embeddingReal S))
  have ht : Measurable t := measurable_realMedian_map μ.condKernel
  set F : W → S := fun w => retractEmbeddingReal S (t w)
  have hF : Measurable F := (measurable_retractEmbeddingReal S).comp ht
  have hF_pair : Measurable (fun w : W => (w, F w)) := measurable_id.prodMk hF
  have hae_prod := ae_prod_ne_zero μ.fst μ.condKernel μ.condKernel huniq
  have hae_dirac : ∀ᵐ w ∂μ.fst, μ.condKernel w = Measure.dirac (F w) := by
    filter_upwards [hae_prod] with w hw
    have h01 := (eq_and_zero_or_one_of_prod_ne_zero (μ.condKernel w) (μ.condKernel w) hw).2
    have h01_real : ∀ s : Set ℝ, MeasurableSet s →
        (μ.condKernel w).map (embeddingReal S) s = 0 ∨
        (μ.condKernel w).map (embeddingReal S) s = 1 := by
      intro s hs
      rw [Measure.map_apply he.measurable hs]
      exact h01 _ (hs.preimage he.measurable)
    have hprob_real : IsProbabilityMeasure ((μ.condKernel w).map (embeddingReal S)) :=
      Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    have hdirac_real : (μ.condKernel w).map (embeddingReal S) = Measure.dirac (t w) :=
      real_zero_one_eq_dirac _ h01_real
    have hrange : t w ∈ Set.range (embeddingReal S) := by
      have h1 : (Measure.dirac (t w)) (Set.range (embeddingReal S)) = 1 := by
        rw [← hdirac_real, Measure.map_apply he.measurable he.measurableSet_range]
        have hpre : embeddingReal S ⁻¹' Set.range (embeddingReal S) = Set.univ := by
          ext s; simp
        rw [hpre, measure_univ]
      rw [Measure.dirac_apply' (t w) he.measurableSet_range] at h1
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at h1
      exact zero_ne_one h1
    have ht_eq : embeddingReal S (F w) = t w := by
      change embeddingReal S (retractEmbeddingReal S (t w)) = t w
      classical
      unfold retractEmbeddingReal
      rw [dif_pos hrange]
      exact hrange.choose_spec
    refine Measure.ext fun A hA => ?_
    have hpre : embeddingReal S ⁻¹' (embeddingReal S '' A) = A :=
      Set.preimage_image_eq A he.injective
    calc μ.condKernel w A
        = μ.condKernel w (embeddingReal S ⁻¹' (embeddingReal S '' A)) := by rw [hpre]
      _ = (μ.condKernel w).map (embeddingReal S) (embeddingReal S '' A) :=
            (Measure.map_apply he.measurable (he.measurableSet_image.mpr hA)).symm
      _ = Measure.dirac (t w) (embeddingReal S '' A) := by rw [hdirac_real]
      _ = Measure.dirac (embeddingReal S (F w)) (embeddingReal S '' A) := by rw [ht_eq]
      _ = (Set.indicator (embeddingReal S '' A) 1) (embeddingReal S (F w)) :=
            Measure.dirac_apply' _ (he.measurableSet_image.mpr hA)
      _ = (Set.indicator A 1) (F w) := by
            by_cases hmem : F w ∈ A
            · have himg : embeddingReal S (F w) ∈ embeddingReal S '' A := ⟨F w, hmem, rfl⟩
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem himg]
              rfl
            · have hnot : embeddingReal S (F w) ∉ embeddingReal S '' A := by
                rintro ⟨s, hs, hse⟩
                exact hmem (he.injective hse ▸ hs)
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
      _ = Measure.dirac (F w) A := (Measure.dirac_apply' (F w) hA).symm
  have hmap : μ = μ.fst.map (fun w => (w, F w)) := by
    have hdet : μ.fst ⊗ₘ μ.condKernel = μ.fst ⊗ₘ Kernel.deterministic F hF := by
      refine Measure.compProd_congr ?_
      filter_upwards [hae_dirac] with w hw
      rw [hw, Kernel.deterministic_apply]
    have hcomp_det : μ.fst ⊗ₘ Kernel.deterministic F hF = μ.fst.map (fun w => (w, F w)) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.compProd_apply hA, Measure.map_apply hF_pair hA]
      calc ∫⁻ w, Kernel.deterministic F hF w (Prod.mk w ⁻¹' A) ∂μ.fst
          = ∫⁻ w, (Set.indicator ((fun w => (w, F w)) ⁻¹' A) 1) w ∂μ.fst := by
              refine lintegral_congr fun w => ?_
              rw [Kernel.deterministic_apply, Measure.dirac_apply' (F w) (hA.preimage measurable_prodMk_left)]
              rfl
        _ = μ.fst ((fun w => (w, F w)) ⁻¹' A) := by
              rw [lintegral_indicator_one (hA.preimage hF_pair)]
    calc μ = μ.fst ⊗ₘ μ.condKernel := (Measure.IsCondKernel.disintegrate (ρ := μ) (ρCond := μ.condKernel)).symm
      _ = μ.fst ⊗ₘ Kernel.deterministic F hF := hdet
      _ = μ.fst.map (fun w => (w, F w)) := hcomp_det
  have hgraph : μ {p : W × S | p.2 ≠ F p.1} = 0 := by
    rw [hmap, Measure.map_apply hF_pair (measurableSet_graph_ne hF)]
    have hempty : (fun w => (w, F w)) ⁻¹' {p : W × S | p.2 ≠ F p.1} = ∅ := by
      ext w; simp
    rw [hempty, measure_empty]
  refine ⟨F, hF, hgraph, hmap, ?_⟩
  intro F' hF' hmap'
  have hF'_pair : Measurable (fun w : W => (w, F' w)) := measurable_id.prodMk hF'
  have hnull : μ.fst {w : W | F' w ≠ F w} = 0 := by
    have hpre : {w : W | F' w ≠ F w} = (fun w => (w, F' w)) ⁻¹' {p : W × S | p.2 ≠ F p.1} := rfl
    rw [hpre, ← Measure.map_apply hF'_pair (measurableSet_graph_ne hF),
      ← hmap', hgraph]
  exact measure_mono_null (fun w hw => hw) hnull

end OMA.P_mo_486561

theorem OMA.solution : type_of% @OMA.S_mo_486561.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W S _ _ _ _ μ₁ μ₂ _ _ hfst huniq
    have hae := OMA.P_mo_486561.ae_prod_ne_zero μ₁.fst μ₁.condKernel μ₂.condKernel huniq
    have hae_eq : ∀ᵐ w ∂μ₁.fst, μ₁.condKernel w = μ₂.condKernel w := by
      filter_upwards [hae] with w hw
      exact (OMA.P_mo_486561.eq_and_zero_or_one_of_prod_ne_zero
        (μ₁.condKernel w) (μ₂.condKernel w) hw).1
    calc μ₁ = μ₁.fst ⊗ₘ μ₁.condKernel :=
            (Measure.IsCondKernel.disintegrate (ρ := μ₁) (ρCond := μ₁.condKernel)).symm
      _ = μ₁.fst ⊗ₘ μ₂.condKernel := Measure.compProd_congr hae_eq
      _ = μ₂.fst ⊗ₘ μ₂.condKernel := by rw [hfst]
      _ = μ₂ := Measure.IsCondKernel.disintegrate (ρ := μ₂) (ρCond := μ₂.condKernel)
  · intro W S _ _ _ _ μ _ huniq
    exact OMA.P_mo_486561.strong_existence_standardBorel μ huniq
  · intro W E _ _ _ _ _ _ _ μ _ huniq
    rcases OMA.P_mo_486561.strong_existence_standardBorel μ huniq with ⟨F, hF, hgraph, hmap, _⟩
    exact ⟨F, hF, hgraph, hmap⟩
