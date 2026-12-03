import OMAStatements.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  intro X _ R S B hrefl hsymm hpack hforb hcard
  classical
  have hU : (S.biUnion (OMA.S_mo_139918.forbidden R)).card < Fintype.card X := by
    refine (Finset.card_biUnion_le).trans_lt (lt_of_le_of_lt ?_ hcard)
    calc ∑ x ∈ S, (OMA.S_mo_139918.forbidden R x).card ≤ ∑ _x ∈ S, B := Finset.sum_le_sum hforb
      _ = S.card * B := by simp
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S.biUnion (OMA.S_mo_139918.forbidden R) := by
    by_contra h
    push_neg at h
    have h2 := Finset.card_le_card (fun y (_ : y ∈ (Finset.univ : Finset X)) => h y)
    simp only [Finset.card_univ] at h2
    omega
  have hR : ∀ s ∈ S, ¬ R s x := by
    intro s hs hr
    apply hx
    rw [Finset.mem_biUnion]
    refine ⟨s, hs, ?_⟩
    unfold OMA.S_mo_139918.forbidden
    simp [hr]
  have hxS : x ∉ S := fun hs => hR x hs (hrefl x)
  refine ⟨insert x S, Finset.subset_insert _ _, ?_, by rw [Finset.card_insert_of_notMem hxS]; omega⟩
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact fun h => hR b hb (hsymm _ _ h)
  · exact hR a ha
  · exact hpack a ha b hb hab
