import OMAStatements.S_mo_341608

open OMA.S_mo_341608 in
theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hch hH
  obtain ⟨f, hfi, hfm⟩ :=
    (@Finset.all_card_le_biUnion_card_iff_exists_injective _ _ (Classical.decEq _) choices).1 hH
  let mid : A → Option V := fun a => match f a with
    | .inl m => some m
    | .inr _ => none
  have hval : ∀ a : A, validRoute edge A B a (sink a) (mid a) := by
    intro a
    have h := hch a (f a) (hfm a)
    simp only [mid]
    rcases hfa : f a with m | a'
    · rw [hfa] at h; exact h
    · rw [hfa] at h; exact h.2
  refine ⟨mid, hval, ?_⟩
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  simp only [routeVertices, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hxa hxb
  have hmid : ∀ c : A, ∀ y, mid c = some y → f c = .inl y ∧ y ∉ A ∧ y ∉ B := by
    intro c y hy
    have hv := hval c
    rw [hy] at hv
    refine ⟨?_, hv.1, hv.2.1⟩
    simp only [mid] at hy
    rcases hfc : f c with m | a'
    · rw [hfc] at hy; simp at hy; rw [hy]
    · rw [hfc] at hy; simp at hy
  have hA : ∀ c : A, (c : V) ∈ A := fun c => c.2
  have hB : ∀ c : A, (sink c : V) ∈ B := fun c => (sink c).2
  have hne : ∀ c d : A, (c : V) ≠ (sink d : V) := by
    intro c d h
    exact Set.disjoint_left.1 hAB (hA c) (h ▸ hB d)
  have hab' : (a : V) ≠ b := fun h => hab (Subtype.ext h)
  have hsab : (sink a : V) ≠ sink b := fun h => hab (sink.injective (Subtype.ext h))
  rcases hxa with (rfl | rfl) | ha
  · rcases hxb with (h | h) | hb
    · exact hab' h
    · exact hne a b h
    · exact (hmid b _ hb).2.1 (hA a)
  · rcases hxb with (h | h) | hb
    · exact hne b a h.symm
    · exact hsab h
    · exact (hmid b _ hb).2.2 (hB a)
  · rcases hxb with (rfl | rfl) | hb
    · exact (hmid a _ ha).2.1 (hA b)
    · exact (hmid a _ ha).2.2 (hB b)
    · exact hab (hfi ((hmid a _ ha).1.trans (hmid b _ hb).1.symm))
