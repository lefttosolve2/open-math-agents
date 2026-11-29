import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R2_H3_R1.H2 := by
  intro q hq _ E hE
  exact div_pos hE (by exact_mod_cast (by omega : 0 < q))
