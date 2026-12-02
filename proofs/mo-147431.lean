import OMAStatements.S_mo_147431

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  rintro Q ⟨k, hk⟩ N
  refine ⟨k, 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
  · simp [Nat.card_Icc]
  · intro n hn
    refine ⟨lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1, k, hk, ?_⟩
    simp
