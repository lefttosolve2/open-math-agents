import OMAStatements.S_mo_64058

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  have hex : ∀ i, ∃ t : Finset V, S i ⊆ t ∧ t ⊆ B i ∧ t.card = k i := by
    intro i
    exact Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  choose T hT using hex
  refine ⟨T, hT, Submodule.span_mono ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, (hT i).1 hi⟩