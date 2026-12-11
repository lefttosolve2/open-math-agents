import OMAStatements.S_mo_374599

theorem OMA.solution : type_of% @OMA.S_mo_374599.main := by
  intro R _ _ A B D f g h_inj h_exact p hp
  simp only [OMA.S_mo_374599.ass, Set.mem_union, Set.mem_iUnion] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  have hsub := associatedPrimes.subset_union_of_exact (h_inj i) (h_exact i) hi
  rcases hsub with hA | hD
  · exact Or.inl ⟨i, hA⟩
  · exact Or.inr ⟨i, hD⟩
