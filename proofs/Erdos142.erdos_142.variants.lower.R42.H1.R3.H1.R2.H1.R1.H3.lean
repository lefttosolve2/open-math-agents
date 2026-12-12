import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1.H3 := by
  intro f h0 hanti hsum
  exact (summable_condensed_iff_of_nonneg h0 (fun {m n} _ hmn => hanti hmn)).mpr hsum
