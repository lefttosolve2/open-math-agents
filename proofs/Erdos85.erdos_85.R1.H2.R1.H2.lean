import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1

-- Step Erdos85.erdos_85.R1.H2.R1.H2
/-! This is the lemma `lt_threshold_iff` proved in the parent reduction `Erdos85.erdos_85.R1`. -/

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R1.H2 := by
  intro n d
  exact OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff
