import OMAStatements.S_mo_423039

-- Credit: @menelikbaye-digitalmethod

open Set

theorem OMA.solution : type_of% @OMA.S_mo_423039.main := by
  classical
  intro O A Q _ _ _ _ _ s t q ht hp hq hsur horbit
  choose C hc hnh using fun x : O => exists_compact_mem_nhds x
  let V (x : O) := q '' interior (C x)
  have cover : (univ : Set Q) ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨x, rfl⟩ := hsur y
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hnh x), rfl⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover V
    (fun i => hq _ isOpen_interior) cover
  let K := ⋃ i ∈ I, C i
  have hK : IsCompact K := I.isCompact_biUnion (fun i _ => hc i)
  refine ⟨K, hK, hp.isCompact_preimage (hK.prod hK), ?_⟩
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (mem_univ (q x)))
  obtain ⟨hiI, y, hy, he⟩ := mem_iUnion.mp hi
  obtain ⟨a, hsa, hta⟩ := (horbit y x).mp he
  have sub : C i ⊆ K := fun _ hz => mem_iUnion₂.mpr ⟨i, hiI, hz⟩
  have hs : Continuous s := hp.continuous.fst
  let W := s ⁻¹' interior (C i)
  have hopen : IsOpen W := isOpen_interior.preimage hs
  obtain ⟨e, ha, hte⟩ := ht a
  let d := e.restr W
  have hd : d.source = e.source ∩ W := e.restr_source' W hopen
  have had : a ∈ d.source := hd.symm ▸ ⟨ha, by change s a ∈ interior (C i); rwa [hsa]⟩
  have htarg : x ∈ d.target := by
    rw [← hta, hte]
    exact d.map_source had
  have hsK (z : d.target) : s (d.symm z) ∈ K := by
    have hf := d.map_target z.property
    rw [hd] at hf
    exact sub (interior_subset hf.2)
  refine ⟨d.target, d.open_target, htarg, fun z => ⟨d.symm z, hsK z⟩, ?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp d.continuousOn_symm).subtype_mk _
  · intro z
    rw [hte]
    exact d.right_inv z.property
