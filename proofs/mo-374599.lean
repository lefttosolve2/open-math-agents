import OMAStatements.S_mo_374599

theorem OMA.solution : type_of% @OMA.S_mo_374599.main := fun R _ _ A B D f g hf hg P hp =>
  let ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  (associatedPrimes.subset_union_of_exact (hf i) (hg i) hi).imp (Set.mem_iUnion_of_mem i) (Set.mem_iUnion_of_mem i)
