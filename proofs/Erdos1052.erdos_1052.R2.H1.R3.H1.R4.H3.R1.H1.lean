import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R1.H1 := by
  classical
  intro V E B r hB
  let incoming := V.filter (fun p => E p r)
  let hit := V.filter (fun p => ∃ q ∈ V, E q p)
  refine ⟨incoming \ hit, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  · intro p hp
    obtain ⟨hin, hfree⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hV, hr⟩ := Finset.mem_filter.mp hin
    exact ⟨hr, fun q hq hqp => hfree (Finset.mem_filter.mpr ⟨hV, q, hq, hqp⟩)⟩
  · have cover : incoming ⊆ (incoming \ hit) ∪ hit := by
      intro p hp
      by_cases h : p ∈ hit
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    exact (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _))
