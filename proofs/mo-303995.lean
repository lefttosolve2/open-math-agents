import OMAStatements.S_mo_303995

open Set OMA.S_mo_303995

private theorem lifts_closed {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {A : Set X} (hA : IsClosed A) : Lifts A := by
  intro L hL
  have h₁ := hA.isClosedMap_subtype_val L hL.isClosed
  have h₂ := hA.isClosedMap_subtype_val Lᶜ hL.isOpen.isClosed_compl
  have hs : (Subtype.val '' L : Set X) ⊆ (Subtype.val '' Lᶜ)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact hb (Subtype.ext hba ▸ ha)
  obtain ⟨H, hH, hl, hr⟩ := exists_clopen_of_closed_subset_open h₁ h₂.isOpen_compl hs
  refine ⟨H, hH, ?_⟩
  ext a
  exact ⟨fun ha => by_contra fun hn => hr ha ⟨a, hn, rfl⟩,
    fun ha => hl ⟨a, ha, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  intro X _ _ _ _ Y Z hY hZ
  exact ⟨lifts_closed (hY.inter hZ), lifts_closed (hY.union hZ)⟩
