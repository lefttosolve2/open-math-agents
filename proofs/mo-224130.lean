import OMAStatements.S_mo_224130
import Mathlib

namespace MO224130

open MeasureTheory ProbabilityTheory Set Filter Topology

-- The quantile function of μ, set to 0 outside the open unit interval.
noncomputable def Q (μ : Measure ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then sInf {x | t ≤ cdf μ x} else 0

lemma galois (μ : Measure ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    sInf {y | t ≤ cdf μ y} ≤ x ↔ t ≤ cdf μ x := by
  have hne : {y | t ≤ cdf μ y}.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht.2)).exists
    exact ⟨y, hy.le⟩
  have hbdd : BddBelow {y | t ≤ cdf μ y} := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds ht.1)).exists
    refine ⟨y, fun z hz => le_of_not_gt fun h => ?_⟩
    exact absurd (lt_of_le_of_lt (le_trans hz (monotone_cdf μ h.le)) hy) (lt_irrefl _)
  constructor
  · intro h
    have key : ∀ y, y ∈ Ioi x → t ≤ cdf μ y := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h hy)
      exact le_trans hz (monotone_cdf μ hzy.le)
    have hrc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall key)
  · intro h
    exact csInf_le hbdd h

lemma Q_le_iff (μ : Measure ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    Q μ t ≤ x ↔ t ≤ cdf μ x := by
  rw [Q, if_pos ht, galois μ ht]

lemma measurable_Q (μ : Measure ℝ) : Measurable (Q μ) := by
  refine measurable_of_Iic fun x => ?_
  have : Q μ ⁻¹' Iic x
      = (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_t | (0 : ℝ) ≤ x}) := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · constructor
      · intro h
        exact Or.inl ⟨ht, (Q_le_iff μ ht x).1 h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact (Q_le_iff μ ht x).2 h
        · exact absurd ht h
    · have hQ0 : Q μ t = 0 := if_neg ht
      constructor
      · intro h
        have h' : Q μ t ≤ x := h
        rw [hQ0] at h'
        exact Or.inr ⟨ht, h'⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h ht
        · have h' : (0 : ℝ) ≤ x := h
          show Q μ t ≤ x
          rw [hQ0]
          exact h'
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

lemma map_Q (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Icc (0 : ℝ) 1)).map (Q μ) = μ := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_Q μ) measurableSet_Iic,
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_apply ((measurable_Q μ) measurableSet_Iic), ← ofReal_cdf]
  have h1 := cdf_le_one μ x
  apply le_antisymm
  · calc volume (Q μ ⁻¹' Iic x ∩ Ioo 0 1) ≤ volume (Ioc 0 (cdf μ x)) := measure_mono (by
          rintro t ⟨ht1, ht2⟩
          have h : Q μ t ≤ x := ht1
          rw [Q_le_iff μ ht2] at h
          exact ⟨ht2.1, h⟩)
      _ = ENNReal.ofReal (cdf μ x) := by rw [Real.volume_Ioc, sub_zero]
  · calc ENNReal.ofReal (cdf μ x) = volume (Ioo 0 (cdf μ x)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Q μ ⁻¹' Iic x ∩ Ioo 0 1) := measure_mono (by
          rintro t ⟨ht1, ht2⟩
          have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ht1, lt_of_lt_of_le ht2 h1⟩
          refine ⟨?_, ht⟩
          show Q μ t ≤ x
          rw [Q_le_iff μ ht]
          exact ht2.le)

lemma cdf_Q (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : cdf μ (Q μ t) = t := by
  apply le_antisymm
  · have hl : Function.leftLim (cdf μ) (Q μ t) = cdf μ (Q μ t) := by
      have h := (cdf μ).measure_singleton (Q μ t)
      rw [measure_cdf μ, measure_singleton] at h
      have h2 : cdf μ (Q μ t) - Function.leftLim (cdf μ) (Q μ t) ≤ 0 := ENNReal.ofReal_eq_zero.1 h.symm
      have h3 := (monotone_cdf μ).leftLim_le (le_refl (Q μ t))
      linarith
    have hlim : Tendsto (cdf μ) (𝓝[<] (Q μ t)) (𝓝 (cdf μ (Q μ t))) :=
      hl ▸ (monotone_cdf μ).tendsto_leftLim (Q μ t)
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => ?_)
    have h : ¬ (Q μ t ≤ y) := not_le.2 hy
    rw [Q_le_iff μ ht] at h
    exact (not_le.1 h).le
  · exact (Q_le_iff μ ht (Q μ t)).1 le_rfl

theorem aux (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    OMA.S_mo_224130.IsoModZero μ (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hF : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hQ := measurable_Q μ
  have hmap := map_Q μ
  have hFQ : ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)), cdf μ (Q μ y) = y := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact cdf_Q μ ht
  refine ⟨cdf μ, Q μ, hF, hQ, ?_, hmap, ?_, hFQ⟩
  · calc μ.map (cdf μ)
        = ((volume.restrict (Icc (0 : ℝ) 1)).map (Q μ)).map (cdf μ) := by rw [hmap]
      _ = (volume.restrict (Icc (0 : ℝ) 1)).map (cdf μ ∘ Q μ) := Measure.map_map hF hQ
      _ = (volume.restrict (Icc (0 : ℝ) 1)).map id := Measure.map_congr hFQ
      _ = _ := Measure.map_id
  · have h : ∀ᵐ x ∂((volume.restrict (Icc (0 : ℝ) 1)).map (Q μ)), Q μ (cdf μ x) = x := by
      have hs : MeasurableSet {x | Q μ (cdf μ x) = x} :=
        measurableSet_eq_fun (hQ.comp hF) measurable_id
      rw [ae_map_iff hQ.aemeasurable hs]
      filter_upwards [hFQ] with t ht
      rw [ht]
    rwa [hmap] at h

end MO224130

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  exact MO224130.aux μ
