import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro k M N h
  refine csSup_le' ?_
  rintro _ ⟨S, hS, f, rfl⟩
  exact le_csSup ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using Finset.card_le_card hT⟩
    ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), f, rfl⟩
