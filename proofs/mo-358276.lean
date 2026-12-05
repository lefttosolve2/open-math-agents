import OMAStatements.S_mo_358276

theorem OMA.solution : type_of% @OMA.S_mo_358276.main := by
  intro n hn
  constructor
  · ext x
    simp only [Set.mem_diff, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ioo, not_or]
    constructor <;> intro h <;> rcases h with ⟨h1, h2⟩
    · exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩
    · exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, ⟨ne_of_gt h1, ne_of_lt h2⟩⟩
  · exact ⟨⟨n/2, by constructor <;> linarith⟩, isPreconnected_Ioo⟩