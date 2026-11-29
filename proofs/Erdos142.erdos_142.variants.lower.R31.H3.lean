import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31.H3 := by
  intro k _ M N h
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  exact le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), f, rfl⟩
