import OMAStatements.S_mo_478468
import Mathlib.Tactic

/-!
# Proof of mo-478468

Proves all four parts of `OMA.S_mo_478468.main` for a Borel σ-ideal `I` on a Polish space `X`:
1. If `x` misses every member of `I`, `Measure.dirac x` vanishes on `I`.
2. Any probability measure vanishing on `I` has a compact set of positive measure by
   inner regularity (`PolishSpace` → `Measure.innerRegular`), hence outside `I`.
3. Pushforward of Lebesgue measure on `unitInterval` along an injective continuous `f`
   assigns measure zero to any `s` meeting `Set.range f` countably.
4. If `I` has a countable cofinal family `(f n)` and `Set.univ ∉ I`, then `⋃ n, f n ∈ I`
   cannot be `Set.univ`, giving a point missing every member of `I`, reducing to (1).
-/

namespace OMA.Proof.mo_478468

open OMA.S_mo_478468 MeasureTheory

end OMA.Proof.mo_478468

open OMA.S_mo_478468 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_478468.main := by
  intro X _ _ _ _ I hmeas _ _ hunion
  have h1 : (∃ x : X, ∀ s ∈ I, x ∉ s) →
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0 := by
    rintro ⟨x, hx⟩
    refine ⟨Measure.dirac x, inferInstance, fun s hs => ?_⟩
    rw [Measure.dirac_apply' x (hmeas s hs)]
    simp [hx s hs]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rintro ⟨μ, hprob, hnull⟩
    have hlt : (0 : ENNReal) < μ Set.univ := by rw [measure_univ]; exact zero_lt_one
    obtain ⟨K, _, hKcomp, hKpos⟩ :=
      Measure.InnerRegular.innerRegular MeasurableSet.univ 0 hlt
    exact ⟨K, hKcomp, fun hKI => hKpos.ne' (hnull K hKI)⟩
  · rintro ⟨f, hfcont, hfinj, hcnt⟩
    let μ₀ : Measure unitInterval := Measure.comap Subtype.val volume
    have hI01 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    have hμ₀_univ : μ₀ Set.univ = 1 := by
      have hinj_val : Function.Injective (Subtype.val : unitInterval → ℝ) := Subtype.val_injective
      have hmeas_emb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      rw [Measure.comap_apply _ hinj_val (fun s hs => hmeas_emb.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      have himg : Subtype.val '' (Set.univ : Set unitInterval) = Set.Icc (0 : ℝ) 1 := by
        ext t; simp
      rw [himg, hI01]
    have : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
    let μ : Measure X := Measure.map f μ₀
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hfcont.measurable.aemeasurable
    refine ⟨μ, inferInstance, fun s hs => ?_⟩
    rw [Measure.map_apply hfcont.measurable (hmeas s hs)]
    have hpre_cnt : (f ⁻¹' s).Countable := by
      have himg : f '' (f ⁻¹' s) = s ∩ Set.range f := Set.image_preimage_eq_inter_range
      have hc : (f '' (f ⁻¹' s)).Countable := himg ▸ hcnt s hs
      have : Countable ↥(f '' (f ⁻¹' s)) := hc.to_subtype
      exact (Function.Injective.countable
        (f := fun x : ↥(f ⁻¹' s) => (⟨f x.1, x.1, x.2, rfl⟩ : ↥(f '' (f ⁻¹' s))))
        (fun x y h => Subtype.ext (hfinj (congrArg Subtype.val h)))).to_set
    have : NullSingletonClass μ₀ := ⟨fun t => by
      have hinj_val : Function.Injective (Subtype.val : unitInterval → ℝ) := Subtype.val_injective
      have hmeas_emb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      rw [Measure.comap_apply _ hinj_val (fun s hs => hmeas_emb.measurableSet_image.mpr hs)
        _ (MeasurableSet.singleton t)]
      simp⟩
    exact hpre_cnt.measure_zero μ₀
  · rintro ⟨f, hfI, hcof⟩
    constructor
    · rintro ⟨μ, _, hnull⟩ hmem
      have h1' : μ Set.univ = 1 := measure_univ
      have h0' : μ Set.univ = 0 := hnull Set.univ hmem
      rw [h1'] at h0'
      exact one_ne_zero h0'
    · intro huniv
      have hU : (⋃ n, f n) ∈ I := hunion f hfI
      have hne : (⋃ n, f n) ≠ Set.univ := fun h => huniv (h ▸ hU)
      have hnon : (Set.univ \ ⋃ n, f n).Nonempty := by
        by_contra hnone
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnone
        exact hne (Set.eq_univ_of_univ_subset hnone)
      rcases hnon with ⟨x, _, hxnot⟩
      refine h1 ⟨x, fun s hs hx => ?_⟩
      obtain ⟨n, hsn⟩ := hcof s hs
      exact hxnot (Set.mem_iUnion.mpr ⟨n, hsn hx⟩)
