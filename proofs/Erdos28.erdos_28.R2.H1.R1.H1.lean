import OMAReductions.R_Erdos28_erdos_28_R2_H1_R1

/-! The dyadic representation count follows from the reduction's cross-term identity. -/

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R1.H1 := by
  exact OMA.R_Erdos28_erdos_28_R2_H1_R1.sumRep_eq
