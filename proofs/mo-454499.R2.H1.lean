import OMAReductions.R_mo_454499_R2

open Set TopologicalSpace

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_mo_454499_R2.H1 := by
  classical
  intro X _ _ _ hlocal
  have hsmall : ∀ x : X, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
    intro x
    obtain ⟨V, hVopen, hxV, hVmetr⟩ := hlocal x
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hVopen hxV
    letI : MetrizableSpace V := hVmetr
    letI : MetrizableSpace K := (Topology.IsEmbedding.inclusion hKV).metrizableSpace
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : SecondCountableTopology K := inferInstance
    exact ⟨interior K, isOpen_interior, hxK,
      (Topology.IsEmbedding.inclusion (interior_subset : interior K ⊆ K)).secondCountableTopology⟩
  choose W hWopen hxW hWsecond using hsmall
  obtain ⟨s, hs, hcover⟩ := LindelofSpace.elim_nhds_subcover W
    (fun x => (hWopen x).mem_nhds (hxW x))
  letI : Countable s := hs.to_subtype
  letI (x : s) : SecondCountableTopology (W x) := hWsecond x
  refine secondCountableTopology_of_countable_cover (U := fun x : s => W x)
    (fun x => hWopen x) ?_
  simpa only [Set.iUnion_subtype] using hcover
