import OMAReductions.R_oeis_a362726_R1_H2_R2

-- Step oeis-a362726.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a362726.R1.H2.R2
-- The reduction file already proves this hypothesis as H1_closed (one kernel decision per prime 7 <= p < 200).

theorem OMA.solution : OMA.R_oeis_a362726_R1_H2_R2.H1 :=
  OMA.R_oeis_a362726_R1_H2_R2.H1_closed
