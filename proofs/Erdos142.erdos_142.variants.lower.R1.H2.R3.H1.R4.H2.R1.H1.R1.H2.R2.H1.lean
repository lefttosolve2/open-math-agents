import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2

/-! Step H1: closed by `first | decide | norm_num | simp | omega`. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1_H2_R2.H1
  first | decide | norm_num | simp | omega
