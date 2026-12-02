import OMAStatements.S_mo_466066

theorem OMA.solution : type_of% @OMA.S_mo_466066.main := by
  classical
  intro d ι _ _ c e
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.comp_apply]
  let s := Finset.univ.image (OMA.S_mo_466066.term c e x)
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  change s.max' hs = 0 ↔ ∃ i, (∀ j, OMA.S_mo_466066.term c e x j ≤ 0) ∧
    OMA.S_mo_466066.term c e x i = 0
  have hm (i : ι) : OMA.S_mo_466066.term c e x i ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
    exact ⟨i, fun j => h ▸ Finset.le_max' s _ (hm j), hi.trans h⟩
  · rintro ⟨i, h, hi⟩
    apply le_antisymm
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
      exact hj ▸ h j
    · exact hi ▸ Finset.le_max' s _ (hm i)
