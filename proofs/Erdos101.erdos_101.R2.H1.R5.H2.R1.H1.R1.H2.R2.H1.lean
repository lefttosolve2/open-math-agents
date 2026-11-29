import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2

/-! Deleting the union of a largest packing of bad edges leaves at least half the vertices. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro V I _ _ U edges bad nonempty small bound
  let packing (P : Finset I) : Prop :=
    (∀ i ∈ P, edges i ⊆ U ∧ bad i) ∧
      (P : Set I).Pairwise (fun i j => Disjoint (edges i) (edges j))
  let packings := Finset.univ.filter packing
  have mem_packing (P : Finset I) : P ∈ packings ↔ packing P := by
    simp [packings]
  have emptyPacking : packing ∅ := by simp [packing]
  obtain ⟨P, hP, largest⟩ := packings.exists_max_image Finset.card
    ⟨∅, (mem_packing ∅).2 emptyPacking⟩
  obtain ⟨eligible, pairwise⟩ := (mem_packing P).1 hP
  let covered := P.biUnion edges
  have sub : covered ⊆ U := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (eligible j hj).1 hxj
  refine ⟨U \ covered, Finset.sdiff_subset, ?_, ?_⟩
  · have cost : covered.card ≤ P.card * 3 :=
      Finset.card_biUnion_le_card_mul P edges 3 (fun j _ => small j)
    have budget := bound P eligible pairwise
    have total := Finset.card_sdiff_add_card_eq_card sub
    omega
  · intro i hi hbad
    have apart (j) (hj : j ∈ P) : Disjoint (edges i) (edges j) := by
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact (Finset.mem_sdiff.mp (hi hxi)).2 (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
    have fresh : i ∉ P := by
      intro hip
      obtain ⟨x, hx⟩ := nonempty i
      exact Finset.disjoint_left.mp (apart i hip) hx hx
    have larger : packing (insert i P) := by
      constructor
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨hi.trans Finset.sdiff_subset, hbad⟩
        · exact eligible j hj
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haP
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact apart b hb
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (apart a haP).symm
          · exact pairwise haP hb hab
    have h := largest (insert i P) ((mem_packing _).2 larger)
    simp [Finset.card_insert_of_notMem fresh] at h
