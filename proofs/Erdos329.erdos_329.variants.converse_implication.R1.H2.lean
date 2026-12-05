import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1

theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H2 := by
  intro S c hS hc h heq
  have := csSup_le hS h
  linarith
