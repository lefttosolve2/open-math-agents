import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases hall : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨a, b, hab, hnadj⟩ := hall
    have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨c, hca, hcb⟩ := hex
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun h => hnadj h.1⟩
