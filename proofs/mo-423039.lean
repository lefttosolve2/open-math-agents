import OMAStatements.S_mo_423039
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_423039.main := by
  classical
  intro O A Q _ _ _ _ _ s t q ht hp hqo hqs hq
  choose C hC hCn using fun x : O => WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
  have hc : (univ : Set Q) ⊆ ⋃ x : O, q '' interior (C x) := by
    intro y _
    obtain ⟨x, rfl⟩ := hqs y
    exact mem_iUnion.mpr ⟨x, mem_image_of_mem q (mem_interior_iff_mem_nhds.mpr (hCn x))⟩
  obtain ⟨I, -, hIf, hI⟩ := isCompact_univ.elim_finite_subcover_image
    (b := (univ : Set O)) (c := fun x => q '' interior (C x))
    (fun x _ => hqo _ isOpen_interior) (by simpa using hc)
  let K := ⋃ i ∈ I, C i
  have hK : IsCompact K := hIf.isCompact_biUnion fun i _ => hC i
  refine ⟨K, hK, hp.isCompact_preimage (hK.prod hK), ?_⟩
  intro x
  have hx : q x ∈ ⋃ i ∈ I, q '' interior (C i) := hI (mem_univ _)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hiI, y, hy, hyx⟩ := mem_iUnion.mp hi
  obtain ⟨a, ha, hat⟩ := (hq y x).mp hyx
  obtain ⟨e, hae, he⟩ := ht a
  let V := e.source ∩ s ⁻¹' interior (C i)
  have hs : Continuous s := continuous_fst.comp hp.continuous
  have hV : IsOpen V := e.open_source.inter (isOpen_interior.preimage hs)
  have haV : a ∈ V := ⟨hae, show s a ∈ interior (C i) by rwa [ha]⟩
  let U := t '' V
  have hU : IsOpen U := ht.isOpenMap V hV
  have hxU : x ∈ U := ⟨a, haV, hat⟩
  have hloc (z : U) : e.symm z.1 ∈ V := by
    obtain ⟨b, hb, hbz⟩ := z.2
    have h : e b = z.1 := he ▸ hbz
    rw [← h, e.left_inv hb.1]
    exact hb
  have htar (z : U) : z.1 ∈ e.target := by
    obtain ⟨b, hb, hbz⟩ := z.2
    rw [← hbz, he]
    exact e.map_source hb.1
  refine ⟨U, hU, hxU, fun z => ⟨e.symm z.1, ?_⟩, ?_, ?_⟩
  · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, interior_subset (hloc z).2⟩⟩
  · exact (e.continuousOn_symm.comp_continuous continuous_subtype_val htar).subtype_mk _
  · intro z
    rw [he]
    exact e.right_inv (htar z)
