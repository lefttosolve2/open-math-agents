import OMAStatements.S_mo_358157
import Mathlib

/-!
# mo-358157: a continuous injection from a σ-compact Hausdorff space is a Borel isomorphism onto its image

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/358157

Proof. Write `X = ⋃ K n` with each `K n` compact (σ-compactness). The restriction of `i` to a
compact `K` is a continuous injection from a compact space into a Hausdorff space, hence a closed
embedding, hence a measurable embedding. So for Borel `s ⊆ X`, `i '' (s ∩ K)` is Borel in `Y`,
and `i '' s = ⋃ n, i '' (s ∩ K n)` is a countable union of Borel sets. Thus `i` is measurable,
injective and maps Borel sets to Borel sets, i.e. it is a measurable embedding, and
`MeasurableEmbedding.equivRange` is the required Borel isomorphism onto `Set.range i`.
-/

namespace OMA.P358157

/-- The image of a Borel set intersected with a compact set is Borel. -/
lemma measurableSet_image_inter_compact {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {i : X → Y} (hi : Continuous i) (hinj : Function.Injective i) {s K : Set X}
    (hK : IsCompact K) (hs : MeasurableSet s) : MeasurableSet (i '' (s ∩ K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K => i x) := hi.comp continuous_subtype_val
  have hj : Function.Injective (fun x : K => i x) := hinj.comp Subtype.val_injective
  have hme : MeasurableEmbedding (fun x : K => i x) :=
    (hc.isClosedEmbedding hj).measurableEmbedding
  have h : i '' (s ∩ K) = (fun x : K => i x) '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hxK⟩, rfl⟩
      exact ⟨⟨x, hxK⟩, hxs, rfl⟩
    · rintro ⟨⟨x, hxK⟩, hxs, rfl⟩
      exact ⟨x, ⟨hxs, hxK⟩, rfl⟩
  rw [h]
  exact hme.measurableSet_image.mpr (measurable_subtype_coe hs)

end OMA.P358157

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have hme : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, fun s hs => ?_⟩
    have h : i '' s = ⋃ n, i '' (s ∩ compactCovering X n) := by
      rw [← Set.image_iUnion, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [h]
    exact MeasurableSet.iUnion fun n =>
      OMA.P358157.measurableSet_image_inter_compact hi hinj (isCompact_compactCovering X n) hs
  let e₀ : X ≃ Set.range i := Equiv.ofInjective i hinj
  have hsymm : Measurable e₀.symm := by
    intro s hs
    have h : e₀.symm ⁻¹' s = Subtype.val ⁻¹' (i '' s) := by
      ext y
      constructor
      · intro h
        exact ⟨e₀.symm y, h, congrArg Subtype.val (e₀.apply_symm_apply y)⟩
      · rintro ⟨x, hx, hxy⟩
        have hyx : e₀.symm y = x := by
          rw [Equiv.symm_apply_eq]
          exact Subtype.ext hxy.symm
        show e₀.symm y ∈ s
        rw [hyx]
        exact hx
    rw [h]
    exact measurable_subtype_coe (hme.measurableSet_image.mpr hs)
  exact ⟨hme, ⟨e₀, hi.measurable.subtype_mk, hsymm⟩, fun x => rfl⟩
