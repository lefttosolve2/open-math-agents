import OMAStatements.S_mo_56853
import Mathlib

open MeasureTheory ProbabilityTheory Set unitInterval Filter Topology

namespace E10b

lemma cdf_cont (m : Measure ℝ) [IsProbabilityMeasure m] (h : ∀ y, m {y} = 0) :
    Continuous (cdf m) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(cdf m).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := (cdf m).measure_singleton x
  rw [measure_cdf, h x] at h1
  have h2 := (cdf m).mono.leftLim_le (le_refl x)
  have h3 : cdf m x - Function.leftLim (cdf m) x ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
  linarith

lemma key (F : ℝ → ℝ) (hc : Continuous F) (hm : Monotone F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∃ s, {x | F x ≤ t} = Iic s ∧ F s = t) ∨ ({x | F x ≤ t} = ∅ ∧ t = 0) := by
  by_cases hne : {x | F x ≤ t}.Nonempty
  · left
    have hbdd : BddAbove {x | F x ≤ t} := by
      obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (h1.eventually (lt_mem_nhds ht1))
      refine ⟨b, fun x hx => ?_⟩
      by_contra hxb
      push Not at hxb
      have := hb x hxb.le
      simp only [mem_ofPred_eq] at hx
      linarith
    have hcl : IsClosed {x | F x ≤ t} := isClosed_le hc continuous_const
    set s := sSup {x | F x ≤ t} with hsdef
    have hs : F s ≤ t := hcl.csSup_mem hne hbdd
    refine ⟨s, ?_, ?_⟩
    · ext x
      simp only [mem_setOf_eq, mem_Iic]
      constructor
      · intro hx; exact le_csSup hbdd hx
      · intro hx; exact (hm hx).trans hs
    · apply le_antisymm hs
      have hgt : ∀ y, s < y → t < F y := by
        intro y hy
        by_contra hh
        push Not at hh
        exact absurd (le_csSup hbdd hh) (not_le.mpr hy)
      have hlim : Tendsto F (𝓝[>] s) (𝓝 (F s)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy => (hgt y hy).le)
  · right
    rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨hne, ?_⟩
    by_contra htne
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp (h0.eventually (gt_mem_nhds htpos))
    have hb' : b ∈ {x | F x ≤ t} := by
      simp only [mem_ofPred_eq]; exact (hb b le_rfl).le
    rw [hne] at hb'
    exact hb'

lemma to_unit (m : Measure ℝ) [IsProbabilityMeasure m] (h : ∀ y, m {y} = 0) :
    ∃ g : ℝ → I, Measurable g ∧ m.map g = volume := by
  have hc := cdf_cont m h
  let g : ℝ → I := fun x => ⟨cdf m x, cdf_nonneg m x, cdf_le_one m x⟩
  have hg : Measurable g := hc.measurable.subtype_mk
  refine ⟨g, hg, ?_⟩
  haveI : IsProbabilityMeasure (m.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hg measurableSet_Iic, unitInterval.volume_Iic]
  have hpre : g ⁻¹' Iic t = {x | cdf m x ≤ (t:ℝ)} := by ext x; rfl
  rw [hpre]
  by_cases ht1 : (t:ℝ) = 1
  · have hu : {x | cdf m x ≤ (t:ℝ)} = univ := by
      ext x; simp [ht1, cdf_le_one]
    rw [hu, measure_univ, ht1, ENNReal.ofReal_one]
  · have ht1' : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    rcases key (cdf m) hc (monotone_cdf m) (tendsto_cdf_atBot m) (tendsto_cdf_atTop m) t t.2.1
      ht1' with ⟨s, hs, hFs⟩ | ⟨he, ht0⟩
    · rw [hs, ← ofReal_cdf, hFs]
    · rw [he, measure_empty, ht0, ENNReal.ofReal_zero]

end E10b

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ hac
  obtain ⟨f, hf, hfν⟩ := MeasureTheory.Measure.exists_measurable_map_eq ν
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨id, measurable_id, ?_⟩
    rw [Measure.map_id]
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hsu : s = univ := eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
      rw [hsu, measure_univ, measure_univ]
  · haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    have hat : ∀ x, μ {x} = 0 := fun x => hac (measure_singleton x)
    set e := embeddingReal (EuclideanSpace ℝ (Fin n))
    have he := measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))
    haveI : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    have hat' : ∀ y, μ.map e {y} = 0 := by
      intro y
      rw [he.map_apply]
      rcases (e ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measure_empty]
      · have hxe : e ⁻¹' {y} = {x} := by
          ext z
          simp only [mem_preimage, mem_singleton_iff] at hx ⊢
          constructor
          · intro hz; exact he.injective (hz.trans hx.symm)
          · rintro rfl; exact hx
        rw [hxe, hat]
    obtain ⟨g, hg, hgm⟩ := E10b.to_unit (μ.map e) hat'
    refine ⟨f ∘ g ∘ e, hf.comp (hg.comp he.measurable), ?_⟩
    rw [← Measure.map_map hf (hg.comp he.measurable), ← Measure.map_map hg he.measurable, hgm, hfν]
