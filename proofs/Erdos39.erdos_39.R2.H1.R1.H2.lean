import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1

-- Step Erdos39.erdos_39.R2.H1.R1.H2: hypothesis H2 of reduction Erdos39.erdos_39.R2.H1.R1
-- The reduction file already proves this hypothesis as `envelope_subexponential`.

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R2_H1_R1.H2 := by
  exact OMA.R_Erdos39_erdos_39_R2_H1_R1.envelope_subexponential
