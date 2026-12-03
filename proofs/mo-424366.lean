import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a, b, hab, hn⟩ := h
    have hc : ∀ a b : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c, hca, hcb⟩ := hc a b
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun h => hn h.1⟩
