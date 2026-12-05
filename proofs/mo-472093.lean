import OMAStatements.S_mo_472093
import Mathlib
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_472093

namespace OMA.Aux

lemma galois (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) (h0 : 0 < u) (h1 : u < 1) (a : ℝ) :
    sInf {r : ℝ | u ≤ cdf μ r} ≤ a ↔ u ≤ cdf μ a := by
  have hne : {r : ℝ | u ≤ cdf μ r}.Nonempty := by
    obtain ⟨r, hr⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)).exists
    exact ⟨r, hr.le⟩
  have hbd : BddBelow {r : ℝ | u ≤ cdf μ r} := by
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds h0))
    refine ⟨b, fun r hr => ?_⟩
    by_contra hlt
    push_neg at hlt
    have := hb r hlt.le
    exact absurd hr (not_le.2 this)
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hev : ∀ᶠ y in nhdsWithin a (Ici a), cdf μ y < u :=
      (cdf μ).right_continuous a |>.eventually (gt_mem_nhds hlt)
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
    obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h hc)
    have hs' : u ≤ cdf μ s := hs
    rcases lt_or_ge s a with hsa | hsa
    · have := (cdf μ).mono hsa.le
      linarith
    · have := hsub ⟨hsa, hsc⟩
      have h2 : cdf μ s < u := this
      linarith
  · intro h
    exact csInf_le hbd h

lemma vol_preimage (s : Set ℝ) (hs : MeasurableSet s) :
    (volume : Measure unitInterval) (Subtype.val ⁻¹' s) = volume (s ∩ Icc (0:ℝ) 1) := by
  have : (volume : Measure unitInterval) = Measure.comap Subtype.val volume := rfl
  rw [this, (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0:ℝ)) (b := 1))).comap_apply]
  rw [Subtype.image_preimage_coe]
  rw [inter_comm]

noncomputable def Hq {α : Type*} (κ : α → Measure ℝ) (x : α) (u : unitInterval) : ℝ :=
  if 0 < (u : ℝ) ∧ (u : ℝ) < 1 then sInf {r : ℝ | (u : ℝ) ≤ cdf (κ x) r} else 0

lemma real_quantile {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) [IsMarkovKernel κ] :
    ∃ H : α → unitInterval → ℝ, Measurable (Function.uncurry H) ∧
      ∀ x, Measure.map (H x) volume = κ x := by
  have hmeas : Measurable (Function.uncurry (Hq (fun x => κ x))) := by
    apply measurable_of_Iic
    intro r
    have hG : Measurable (fun p : α × unitInterval => cdf (κ p.1) r) := by
      have : (fun p : α × unitInterval => cdf (κ p.1) r) =
          fun p => ((κ p.1) (Iic r)).toReal := by
        funext p; rw [cdf_eq_real]; rfl
      rw [this]
      exact ((Kernel.measurable_coe κ measurableSet_Iic).comp measurable_fst).ennreal_toReal
    have hc : MeasurableSet {p : α × unitInterval | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
      apply MeasurableSet.inter
      · exact measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd)
      · exact measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
    have : (Function.uncurry (Hq (fun x => κ x))) ⁻¹' Iic r =
        ({p : α × unitInterval | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} ∩
          {p | (p.2 : ℝ) ≤ cdf (κ p.1) r}) ∪
        ({p : α × unitInterval | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}ᶜ ∩ {_p | 0 ≤ r}) := by
      ext ⟨x, u⟩
      by_cases hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1
      · simp only [Function.uncurry, Hq, hu, mem_preimage, mem_Iic, mem_union, mem_inter_iff,
          mem_setOf_eq, mem_compl_iff, and_self, if_true, not_true_eq_false, false_and, or_false,
          true_and]
        exact galois _ _ hu.1 hu.2 r
      · show (if 0 < (u : ℝ) ∧ (u : ℝ) < 1 then sInf {r : ℝ | (u : ℝ) ≤ cdf (κ x) r} else 0) ≤ r ↔ _
        rw [if_neg hu]
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
        tauto
    rw [this]
    refine (hc.inter (measurableSet_le (measurable_subtype_coe.comp measurable_snd) hG)).union ?_
    exact hc.compl.inter (MeasurableSet.const _)
  refine ⟨Hq (fun x => κ x), hmeas, ?_⟩
  · intro x
    haveI : IsProbabilityMeasure (κ x) := inferInstance
    apply Measure.ext_of_Iic
    intro a
    have hH : Measurable (Hq (fun x => κ x) x) := hmeas.comp measurable_prodMk_left
    rw [Measure.map_apply hH measurableSet_Iic]
    have hae : (Hq (fun x => κ x) x) ⁻¹' Iic a =ᵐ[volume]
        {u : unitInterval | (u : ℝ) ≤ cdf (κ x) a} := by
      have hnull : ∀ᵐ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
        rw [ae_iff]
        refine measure_mono_null (t := Subtype.val ⁻¹' ({0, 1} : Set ℝ)) ?_ ?_
        · intro u hu
          simp only [mem_setOf_eq, not_and_or, not_lt] at hu
          have h1 := u.2.1
          have h2 := u.2.2
          simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
          rcases hu with hu | hu
          · left; exact le_antisymm hu h1
          · right; exact le_antisymm h2 hu
        · rw [vol_preimage _ (by measurability)]
          exact measure_mono_null inter_subset_left ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
      filter_upwards [hnull] with u hu
      refine propext ?_
      show Hq (fun x => κ x) x u ≤ a ↔ (u : ℝ) ≤ cdf (κ x) a
      rw [Hq, if_pos hu]
      exact galois _ _ hu.1 hu.2 a
    rw [measure_congr hae]
    have hg0 := cdf_nonneg (κ x) a
    have hset : {u : unitInterval | (u : ℝ) ≤ cdf (κ x) a} = Subtype.val ⁻¹' (Iic (cdf (κ x) a)) := rfl
    rw [hset, vol_preimage _ measurableSet_Iic]
    have : Iic (cdf (κ x) a) ∩ Icc (0:ℝ) 1 = Icc 0 (cdf (κ x) a) := by
      have hg1 := cdf_le_one (κ x) a
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Icc, sub_zero]
    conv_rhs => rw [← measure_cdf (κ x)]
    rw [(cdf (κ x)).measure_Iic (tendsto_cdf_atBot _) a, sub_zero]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_472093.main := by
  intro d hd v K _ hK
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (PathSpace d)
  haveI : Nonempty (PathSpace d) := ⟨0⟩
  haveI : IsMarkovKernel (K.map e) := Kernel.IsMarkovKernel.map K he.measurable
  obtain ⟨H, hHm, hH⟩ := OMA.Aux.real_quantile (K.map e)
  let g : ℝ → PathSpace d := Function.extend e id (fun _ => (0 : PathSpace d))
  have hg : Measurable g := he.measurable_extend measurable_id measurable_const
  have hge : ∀ p, g (e p) = p := fun p => he.injective.extend_apply _ _ p
  have hHx : ∀ x, Measurable (H x) := fun x => hHm.comp measurable_prodMk_left
  refine ⟨fun x u => g (H x u), hg.comp hHm, fun x => ⟨?_, ?_⟩⟩
  · show Measure.map (g ∘ H x) volume = _
    rw [← Measure.map_map hg (hHx x), hH x, Kernel.map_apply _ he.measurable,
      Measure.map_map hg he.measurable]
    have : g ∘ e = id := funext hge
    rw [this, Measure.map_id]
  · have h1 : ∀ᵐ y ∂(Measure.map (H x) volume), Sol v x (g y) := by
      rw [hH x, Kernel.map_apply _ he.measurable, he.ae_map_iff]
      filter_upwards [hK x] with p hp
      rwa [hge]
    exact ae_of_ae_map (hHx x).aemeasurable h1
