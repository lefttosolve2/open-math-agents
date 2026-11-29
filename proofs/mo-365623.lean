import OMAStatements.S_mo_365623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365623.main) := by
  intro h
  rcases h 1 ⟨0, rfl⟩ with ⟨S, hS, hsum⟩
  have hSempty : S = ∅ := by
    rw [Finset.Ico_self] at hS
    exact Finset.subset_empty.mp hS
  rw [hSempty] at hsum
  simp [OMA.S_mo_365623.signedSum] at hsum
