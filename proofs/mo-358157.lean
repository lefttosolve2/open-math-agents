import OMAStatements.S_mo_358157
import Mathlib

open MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have hme : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, fun s hs => ?_⟩
    have hU : i '' s = ⋃ n, i '' (s ∩ compactCovering X n) := by
      rw [← Set.image_iUnion, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [hU]
    refine MeasurableSet.iUnion (fun n => ?_)
    have hK := isCompact_compactCovering X n
    haveI : CompactSpace (compactCovering X n) := isCompact_iff_compactSpace.mp hK
    have hf : IsClosedEmbedding (fun x : compactCovering X n => i x) :=
      (hi.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
    have hme' := hf.measurableEmbedding
    have heq : i '' (s ∩ compactCovering X n) =
        (fun x : compactCovering X n => i x) '' (Subtype.val ⁻¹' s) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨x, h2, h1, rfl⟩
      · rintro ⟨x, h2, h1, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
    rw [heq]
    exact hme'.measurableSet_image.mpr (measurable_subtype_coe hs)
  have hinv : Measurable (Equiv.ofInjective i hinj).symm := by
    intro s hs
    have heq : (Equiv.ofInjective i hinj).symm ⁻¹' s = Subtype.val ⁻¹' (i '' s) := by
      ext ⟨y, x, rfl⟩
      simp only [Set.mem_preimage, Equiv.ofInjective_symm_apply]
      exact hinj.mem_set_image.symm
    rw [heq]
    exact measurable_subtype_coe (hme.measurableSet_image' hs)
  exact ⟨hme, ⟨Equiv.ofInjective i hinj, hi.measurable.subtype_mk, hinv⟩, fun x => rfl⟩
