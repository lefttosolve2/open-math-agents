import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R1.H1 := by
  intro α V T R hTV hsym hdeg
  revert hTV
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hTV
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  let C : α → Prop := fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z
  have hsub : T.filter (fun y => ¬ C y) ⊂ T :=
    Finset.filter_ssubset.mpr ⟨x, hx, by simp [C]⟩
  obtain ⟨U', hU'T', hcard, hdisj⟩ :=
    ih _ hsub ((Finset.filter_subset _ _).trans hTV)
  have hmem : ∀ y ∈ U', y ≠ x ∧ ∀ z ∈ V, R x z → ¬ R y z := by
    intro y hy
    have h := Finset.mem_filter.mp (hU'T' hy)
    have h2 := h.2
    simp only [C, not_or, not_exists, not_and] at h2
    exact ⟨h2.1, h2.2⟩
  have hxU' : x ∉ U' := fun h => (hmem x h).1 rfl
  have hC : (T.filter C).card ≤ 25 := by
    by_cases hN : ∃ z0 ∈ V, R x z0
    · obtain ⟨z0, hz0, hxz0⟩ := hN
      calc (T.filter C).card
          ≤ ((V.filter (R x)).biUnion (fun z => V.filter (R z))).card := by
            apply Finset.card_le_card
            intro y hy
            rw [Finset.mem_filter] at hy
            rw [Finset.mem_biUnion]
            rcases hy.2 with heq | ⟨z, hz, hxz, hyz⟩
            · rw [heq]
              exact ⟨z0, Finset.mem_filter.mpr ⟨hz0, hxz0⟩,
                Finset.mem_filter.mpr ⟨hTV hx, hsym x (hTV hx) z0 hz0 hxz0⟩⟩
            · exact ⟨z, Finset.mem_filter.mpr ⟨hz, hxz⟩,
                Finset.mem_filter.mpr ⟨hTV hy.1, hsym y (hTV hy.1) z hz hyz⟩⟩
        _ ≤ ∑ z ∈ V.filter (R x), (V.filter (R z)).card := Finset.card_biUnion_le
        _ ≤ ∑ z ∈ V.filter (R x), 5 :=
            Finset.sum_le_sum (fun z hz => hdeg z (Finset.mem_filter.mp hz).1)
        _ ≤ 25 := by
            rw [Finset.sum_const, smul_eq_mul]
            have := hdeg x (hTV hx)
            omega
    · calc (T.filter C).card ≤ ({x} : Finset α).card := by
            apply Finset.card_le_card
            intro y hy
            rw [Finset.mem_filter] at hy
            rcases hy.2 with h | ⟨z, hz, hxz, _⟩
            · simp [h]
            · exact absurd ⟨z, hz, hxz⟩ hN
        _ ≤ 25 := by simp
  refine ⟨insert x U', ?_, ?_, ?_⟩
  · exact Finset.insert_subset hx (hU'T'.trans (Finset.filter_subset _ _))
  · have hsplit : T.card ≤ (T.filter C).card + (T.filter (fun y => ¬ C y)).card := by
      calc T.card ≤ (T.filter C ∪ T.filter (fun y => ¬ C y)).card := by
            apply Finset.card_le_card
            intro y hy
            by_cases h : C y <;> simp [hy, h]
        _ ≤ _ := Finset.card_union_le _ _
    rw [Finset.card_insert_of_notMem hxU']
    omega
  · intro a ha b hb hab z hz hra hrb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact (hmem b hb).2 z hz hra hrb
    · exact (hmem a ha).2 z hz hrb hra
    · exact hdisj a ha b hb hab z hz hra hrb
