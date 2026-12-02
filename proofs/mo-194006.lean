import OMAStatements.S_mo_194006

theorem OMA.solution : type_of% @OMA.S_mo_194006.main := by
  have h : ∀ B₁ ∈ (Finset.univ : Finset (Finset (Fin 3))), ∀ B₂ ∈ (Finset.univ : Finset (Finset (Fin 3))),
      B₁.card = 2 → B₂.card = 2 →
      ∃ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), B₁.image f = B₂ ∧
        ∀ X ∈ (Finset.univ : Finset (Finset (Fin 3))),
          X ⊆ B₁ → ((B₁ \ X) ∪ X.image f).card = 2 := by decide
  simpa only [Finset.mem_univ, true_implies, true_and] using h
