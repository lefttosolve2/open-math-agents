import OMAStatements.S_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨b, ?_, d, ?_, hbd⟩
    · simp [h1, h2.symm]
    · simp [h4.symm, h3]
  · rintro ⟨a, c, hac, hcard⟩
    rw [Finset.one_lt_card] at hcard
    obtain ⟨b, hb, d, hd, hbd⟩ := hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    refine ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm, hbd,
      G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
