import OMAStatements.S_mo_424366

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    rcases h with ⟨a, b, hab, hnot⟩
    have hc : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    rcases hc with ⟨c, hca, hcb⟩
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, fun ⟨h1, _, _⟩ => hnot h1⟩
