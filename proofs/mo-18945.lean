import OMAStatements.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set

theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  constructor
  · intro h A B f g _ _ _ _
    rw [isInitial_iff_isEmpty, isInitial_iff_isEmpty, isInitial_iff_isEmpty,
      Scheme.isEmpty_pullback_iff]
    rw [← Set.range_eq_empty_iff (f := f), ← Set.range_eq_empty_iff (f := g)]
    constructor
    · intro hd
      by_contra! hn
      have hf := f.isOpenMap (Set.univ : Set A) isOpen_univ
      have hg := g.isOpenMap (Set.univ : Set B) isOpen_univ
      rw [Set.image_univ] at hf hg
      have hmeet := nonempty_preirreducible_inter hf hg hn.1 hn.2
      exact hmeet.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hd)
    · rintro (hf | hg)
      · simp [hf]
      · simp [hg]
  · intro h
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hu hv hU hV
    let U' : S.Opens := ⟨U, hu⟩
    let V' : S.Opens := ⟨V, hv⟩
    have ht := h _ _ U'.ι V'.ι
    rw [isInitial_iff_isEmpty, isInitial_iff_isEmpty, isInitial_iff_isEmpty,
      Scheme.isEmpty_pullback_iff, ← Set.range_eq_empty_iff (f := U'.ι),
      ← Set.range_eq_empty_iff (f := V'.ι), Scheme.Opens.range_ι, Scheme.Opens.range_ι,
      Set.disjoint_iff_inter_eq_empty] at ht
    exact Set.nonempty_iff_ne_empty.mpr fun he =>
      (ht.mp he).elim hU.ne_empty hV.ne_empty
