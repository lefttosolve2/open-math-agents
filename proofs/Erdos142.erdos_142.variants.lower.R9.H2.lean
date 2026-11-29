import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9.H2 := by
  intro k _ M N h
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  exact le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), f, rfl⟩
