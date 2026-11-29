import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Step H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1, the prime-power estimate,
is already established inside that reduction as `primary_bound` (the primary part of
`d (y ^ r - 1)` lies in a single cyclotomic value `Φ_e(y) ≤ (y + 1) ^ φ(e)`).
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.primary_bound
