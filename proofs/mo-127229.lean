import OMAStatements.S_mo_127229

theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk _ _ hadj S hS
  by_contra! h
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.1 h
  simp at ha hb hd
  have cyc : ∀ i j, i ≠ j → c i ∈ S → c j ∈ S → OMA.S_mo_127229.CycAdj k i j := fun i j hij hi hj =>
    not_not.1 fun hn => hS _ hi _ hj ((hadj i j hij).2 hn)
  have := cyc a b hab ha hb; have := cyc a d had ha hd; have := cyc b d hbd hb hd
  simp only [OMA.S_mo_127229.CycAdj, Fin.ext_iff] at *
  omega
