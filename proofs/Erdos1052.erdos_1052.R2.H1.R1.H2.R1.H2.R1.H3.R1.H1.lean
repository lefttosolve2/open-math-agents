import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of
-- reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @prbuckley
-- The merged parent already proves this as mixed_donor_support_slack.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1.mixed_donor_support_slack
