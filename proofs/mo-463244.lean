import OMAStatements.S_mo_463244

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  intro D mem hE φ h
  rcases h with ⟨A, hA, hφ⟩
  rcases hE with ⟨e, he⟩
  have hpre : ∀ y, mem y e → ∃ z, mem z y ∧ mem z e := by
    intro y hy
    exact False.elim (he y hy)
  have hcon := hA e hpre
  rcases hcon with ⟨y, hyA, hye⟩
  exact he y hye
