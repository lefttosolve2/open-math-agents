import OMAReductions.R_oeis_a074987_R1_H1_R1_H2_R1

-- Step oeis-a074987.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a074987.R1.H1.R1.H2.R1.
-- Credit: the reduction by MBimrose already proves H1 (theorem H1_proved); this file submits that proof for the step.

theorem OMA.solution : OMA.R_oeis_a074987_R1_H1_R1_H2_R1.H1 := by
  open OMA.R_oeis_a074987_R1_H1_R1_H2_R1 in exact H1_proved
