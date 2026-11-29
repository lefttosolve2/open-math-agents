import OMAStatements.S_arxiv_2207_01448

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448.main := by
  classical
  intro a ha k hk S hcard hS
  by_contra! h
  obtain ⟨_, _, hinj, hpos, _, hgreedy⟩ := ha
  have hsub : S.image a ⊆ Finset.Ioo 0 k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ioo]
    exact ⟨hpos i, lt_of_le_of_ne (hgreedy i k (hS i hi) fun j _ => h j) (h i)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Ioo] at hc
  omega
