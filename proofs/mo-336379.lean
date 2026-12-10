import OMAStatements.S_mo_336379
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336379.main) := by
  intro h
  exact h (fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) (by decide)
    ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
