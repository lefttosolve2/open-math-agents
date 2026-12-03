import OMAStatements.S_mo_341608

open Set OMA.S_mo_341608

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  classical
  intro V edge A B hd sink choices hvalid hHall
  letI : DecidableEq (V ⊕ A) := Classical.decEq _
  obtain ⟨f,hfinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  let mid (a : A) := (f a).elim some (fun _ => none)
  have hm (a : A) : validRoute edge A B a (sink a) (mid a) := by
    have hh := hvalid a (f a) (hf a)
    cases he : f a <;> simp_all [mid]
  have hsome {a : A} {u : V} (h : mid a = some u) : f a = Sum.inl u := by
    cases he : f a <;> simp_all [mid]
  have hout {a : A} {u : V} (h : mid a = some u) : u ∉ A ∧ u ∉ B := by
    have hh := hm a
    rw [h] at hh
    exact ⟨hh.1,hh.2.1⟩
  refine ⟨mid,hm,?_⟩
  intro a b hab
  apply Set.disjoint_left.mpr
  intro u hua hub
  simp only [routeVertices,mem_union,mem_insert_iff,mem_singleton_iff,mem_setOf_eq] at hua hub
  have ha : (a:V) ∈ A := a.property
  have hb : (b:V) ∈ A := b.property
  have hsa : ((sink a : B):V) ∈ B := (sink a).property
  have hsb : ((sink b : B):V) ∈ B := (sink b).property
  rcases hua with (rfl | rfl) | hma
  · rcases hub with (he | he) | hmb
    · exact hab (Subtype.ext he)
    · exact Set.disjoint_left.mp hd ha (he.symm ▸ hsb)
    · exact (hout hmb).1 ha
  · rcases hub with (he | he) | hmb
    · exact Set.disjoint_left.mp hd (he.symm ▸ hb) hsa
    · exact hab (sink.injective (Subtype.ext he))
    · exact (hout hmb).2 hsa
  · rcases hub with (rfl | rfl) | hmb
    · exact (hout hma).1 hb
    · exact (hout hma).2 hsb
    · exact hab (hfinj ((hsome hma).trans (hsome hmb).symm))
