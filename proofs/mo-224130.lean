import OMAStatements.S_mo_224130

namespace OMA.X_mo_224130

open MeasureTheory ProbabilityTheory Set Filter Function

lemma cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hjump : ENNReal.ofReal (cdf μ x - leftLim (cdf μ) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, measure_singleton]
  have hleft : leftLim (cdf μ) x = cdf μ x :=
    le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hjump))
  have hright : rightLim (cdf μ) x = cdf μ x :=
    (monotone_cdf μ).continuousWithinAt_Ioi_iff_rightLim_eq.mp
      (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x))
  exact (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.mpr (hleft.trans hright.symm)

noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

lemma quantile_spec (μ : Measure ℝ) (hc : Continuous (cdf μ : ℝ → ℝ))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf μ (quantile μ u) = u ∧ ∀ x, quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [quantile, if_pos hu]
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  let S : Set ℝ := {x | u ≤ cdf μ x}
  have hS : S.Nonempty := ⟨b, hb.le⟩
  have hlower : BddBelow S := by
    refine ⟨a, ?_⟩
    intro x hx
    by_contra! hxa
    have hlt : cdf μ x < u := ((monotone_cdf μ) hxa.le).trans_lt ha
    exact hlt.not_ge hx
  have hclosed : IsClosed S := isClosed_le continuous_const hc
  have hmem : u ≤ cdf μ (sInf S) := hclosed.csInf_mem hS hlower
  have hab : a ≤ b := by
    by_contra! h
    exact (not_le_of_gt (ha.trans hb)) ((monotone_cdf μ) h.le)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hc.continuousOn
    (show u ∈ Icc (cdf μ a) (cdf μ b) from ⟨ha.le, hb.le⟩)
  have hxS : x ∈ S := hx.ge
  refine ⟨le_antisymm ((monotone_cdf μ) (csInf_le hlower hxS) |>.trans hx.le) hmem, ?_⟩
  intro x
  exact ⟨fun h => hmem.trans ((monotone_cdf μ) h), fun h => csInf_le hlower h⟩

lemma measurable_quantile (μ : Measure ℝ) (hc : Continuous (cdf μ : ℝ → ℝ)) :
    Measurable (quantile μ) := by
  refine measurable_of_Iic fun x => ?_
  let U := Ioo (0 : ℝ) 1
  have heq : quantile μ ⁻¹' Iic x =
      (U ∩ Iic (cdf μ x)) ∪ (Uᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' Iic x) := by
    ext u
    by_cases hu : u ∈ U
    · have h := (quantile_spec μ hc hu).2 x
      simpa [U, hu, mem_preimage, mem_Iic] using h
    · simp [U, hu, quantile]
  rw [heq]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iic))

noncomputable def uniformMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

lemma almost_everywhere_interior : ∀ᵐ u ∂uniformMeasure, u ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma quantile_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hc : Continuous (cdf μ : ℝ → ℝ)) :
    uniformMeasure.map (quantile μ) = μ := by
  have : IsFiniteMeasure uniformMeasure := by
    unfold uniformMeasure
    infer_instance
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ hc) measurableSet_Iic]
  have hpre : quantile μ ⁻¹' Iic x =ᵐ[uniformMeasure] Iic (cdf μ x) :=
    almost_everywhere_interior.mono fun u hu => propext ((quantile_spec μ hc hu).2 x)
  rw [measure_congr hpre, uniformMeasure, Measure.restrict_apply measurableSet_Iic,
    ← ofReal_cdf]
  have heq : Iic (cdf μ x) ∩ Icc (0 : ℝ) 1 = Icc 0 (cdf μ x) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (cdf_le_one μ x)⟩⟩
  rw [heq, Real.volume_Icc, sub_zero]

end OMA.X_mo_224130

open MeasureTheory ProbabilityTheory Filter
open OMA.X_mo_224130

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  change OMA.S_mo_224130.IsoModZero μ uniformMeasure
  have hf := cdf_continuous μ
  have hg := measurable_quantile μ hf
  have hmap := quantile_pushforward μ hf
  have hright : (fun u => cdf μ (quantile μ u)) =ᵐ[uniformMeasure] id :=
    almost_everywhere_interior.mono fun _ hu => (quantile_spec μ hf hu).1
  refine ⟨cdf μ, quantile μ, hf.measurable, hg, ?_, hmap, ?_, hright⟩
  · have hcomp : uniformMeasure.map ((cdf μ : ℝ → ℝ) ∘ quantile μ) = uniformMeasure :=
      (Measure.map_congr hright).trans Measure.map_id
    rwa [← Measure.map_map hf.measurable hg, hmap] at hcomp
  · have hleft : ∀ᵐ x ∂uniformMeasure.map (quantile μ), quantile μ (cdf μ x) = x := by
      apply (ae_map_iff (p := fun x => quantile μ (cdf μ x) = x) hg.aemeasurable
        (measurableSet_eq_fun (hg.comp hf.measurable) measurable_id)).mpr
      filter_upwards [hright] with u hu
      rw [show cdf μ (quantile μ u) = u from hu]
    simpa only [hmap] using hleft
