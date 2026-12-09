import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H2 :=
  fun _ _ _ a b c => Eq.trans ((Nat.modEq_iff_dvd' b).2 c).symm (Nat.mod_eq_of_lt a)
