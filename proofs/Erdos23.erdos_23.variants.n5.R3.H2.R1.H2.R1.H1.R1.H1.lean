import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H1
  intro G _ U _ hex
  obtain ⟨g, hg⟩ := hex
  exact OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.c5_hom_cut_bounds G U g hg
