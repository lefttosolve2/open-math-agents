import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- The reduction file already proves this statement as primary_bound (the primary factor of
-- y^r - 1 at p lies in one cyclotomic value Phi_e(y) <= (y+1)^phi(e), and 2(u+1)phi(r) <= r).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.primary_bound
