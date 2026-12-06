import OMAStatements.S_mo_240470

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  constructor
  · intro n σ j h
    apply Equiv.ext
    intro i
    change σ i = i
    by_cases hij : i=j
    · subst i
      by_contra hne
      have hne' : σ j ≠ j := by simpa using hne
      have hfix := h (σ j) hne'
      have : j=σ j := σ.injective (by simpa using hfix.symm)
      exact hne' this.symm
    · simpa using h i hij
  · intro n
    simpa using (Fintype.card_perm (α := Fin n))