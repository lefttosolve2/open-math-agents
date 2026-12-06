import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1

-- Step Erdos85.erdos_85.R1.H2.R1.H2: hypothesis H2 of reduction Erdos85.erdos_85.R1.H2.R1
-- Credit: @Asynonymous
-- H2 is the parent reduction's public threshold equivalence.

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R1.H2 := by
  intro n d
  exact OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff
