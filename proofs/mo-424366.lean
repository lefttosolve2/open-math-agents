import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  classical
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a, b, hab, hn⟩ := h
    have third : ∀ a b : Fin 4, ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
    obtain ⟨c, hac, hbc⟩ := third a b
    exact ⟨a, b, c, hab, hac, hbc, fun ht => hn ht.1⟩
