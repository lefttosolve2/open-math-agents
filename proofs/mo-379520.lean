import OMAStatements.S_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V instF instD G instR
  constructor
  · rintro ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,habG,hbcG,hcdG,hdaG⟩
    refine ⟨a,c,hac, Finset.one_lt_card_iff.mpr ?_⟩
    exact ⟨b,d, by simp [habG, hbcG.symm], by simp [hdaG.symm, hcdG], hbd⟩
  · rintro ⟨a,c,hac,h⟩
    obtain ⟨b,d,hb,hd,hbd⟩ := Finset.one_lt_card_iff.mp h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    refine ⟨a,b,c,d, ?_,hac,?_,?_,hbd,?_,hb.1,hb.2.symm,hd.2,hd.1.symm⟩
    · exact G.ne_of_adj hb.1
    · exact G.ne_of_adj hd.1
    · exact (G.ne_of_adj hb.2).symm
    · exact G.ne_of_adj hd.2