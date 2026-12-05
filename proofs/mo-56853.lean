import OMAStatements.S_mo_56853
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval

theorem mo56853_push_unif (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h0 : ∀ x, ρ {x} = 0) :
    ∃ G : ℝ → I, Measurable G ∧ ρ.map G = volume := by
  have hmono : Monotone (cdf ρ) := monotone_cdf ρ
  have hcont : Continuous (cdf ρ) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (cdf ρ).rightLim_eq x]
    have h1 := (cdf ρ).measure_singleton x
    rw [measure_cdf, h0 x] at h1
    have h2 : cdf ρ x - Function.leftLim (cdf ρ) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
    have h3 := hmono.leftLim_le (le_refl x)
    linarith
  have hG : Measurable (fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) :=
    hcont.measurable.subtype_mk
  have key : ∀ t : ℝ, t < 1 → ρ {x | cdf ρ x ≤ t} = ENNReal.ofReal t := by
    intro t ht1
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds ht1)).exists
    rcases Set.eq_empty_or_nonempty {x | cdf ρ x ≤ t} with hSe | hSne
    · have ht0 : t ≤ 0 := by
        by_contra h
        rw [not_le] at h
        obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds h)).exists
        have ha' : a ∈ {x | cdf ρ x ≤ t} := ha.le
        rw [hSe] at ha'
        exact ha'
      rw [hSe, measure_empty, ENNReal.ofReal_of_nonpos ht0]
    · have hSbdd : BddAbove {x | cdf ρ x ≤ t} := ⟨b, fun x hx => by
        by_contra hxb
        rw [not_le] at hxb
        have h1 := hmono hxb.le
        have hx' : cdf ρ x ≤ t := hx
        linarith⟩
      have hScl : IsClosed {x | cdf ρ x ≤ t} := isClosed_le hcont continuous_const
      have hc : cdf ρ (sSup {x | cdf ρ x ≤ t}) ≤ t := hScl.csSup_mem hSne hSbdd
      have hSeq : {x | cdf ρ x ≤ t} = Iic (sSup {x | cdf ρ x ≤ t}) := by
        ext x
        constructor
        · intro hx; exact le_csSup hSbdd hx
        · intro hx; exact (hmono hx).trans hc
      have hcb : sSup {x | cdf ρ x ≤ t} ≤ b := by
        by_contra hxb
        rw [not_le] at hxb
        have h1 := hmono hxb.le
        linarith
      have hFc : cdf ρ (sSup {x | cdf ρ x ≤ t}) = t := by
        obtain ⟨c', hc'mem, hc'⟩ := intermediate_value_Icc hcb hcont.continuousOn ⟨hc, hb.le⟩
        have h1 : c' ≤ sSup {x | cdf ρ x ≤ t} := le_csSup hSbdd (show cdf ρ c' ≤ t from hc'.le)
        have h2 : c' = sSup {x | cdf ρ x ≤ t} := le_antisymm h1 hc'mem.1
        rw [← h2]; exact hc'
      rw [hSeq, ← ofReal_cdf, hFc]
  refine ⟨_, hG, ?_⟩
  have : IsProbabilityMeasure (ρ.map fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) :=
    Measure.isProbabilityMeasure_map hG.aemeasurable
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hG measurableSet_Iic, unitInterval.volume_Iic]
  have hpre : (fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) ⁻¹' Iic t
      = {x | cdf ρ x ≤ (t : ℝ)} := by
    ext x; exact Iff.rfl
  rw [hpre]
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · exact key _ ht
  · have huniv : {x | cdf ρ x ≤ (t : ℝ)} = univ := by
      ext x; simp [ht, cdf_le_one]
    rw [huniv, measure_univ, ht, ENNReal.ofReal_one]

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ hac
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨id, measurable_id, ?_⟩
    rw [Measure.map_id]
    ext s hs
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [h.eq_univ]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨e, he⟩ := exists_measurableEmbedding_real (EuclideanSpace ℝ (Fin n))
    have : IsProbabilityMeasure (μ.map e) :=
      Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    have h0 : ∀ x, (μ.map e) {x} = 0 := by
      intro x
      rw [Measure.map_apply he.measurable (measurableSet_singleton x)]
      exact hac ((Set.subsingleton_singleton.preimage he.injective).measure_zero volume)
    obtain ⟨G, hG, hGmap⟩ := mo56853_push_unif (μ.map e) h0
    obtain ⟨f, hf, hfmap⟩ := ν.exists_measurable_map_eq
    refine ⟨f ∘ G ∘ e, hf.comp (hG.comp he.measurable), ?_⟩
    rw [← Measure.map_map hf (hG.comp he.measurable), ← Measure.map_map hG he.measurable,
      hGmap, hfmap]
