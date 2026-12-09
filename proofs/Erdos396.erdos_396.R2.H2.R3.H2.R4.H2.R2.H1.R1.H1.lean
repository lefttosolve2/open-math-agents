import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1.H1 :=
  fun _ _ _ a b c => Eq.trans ((Nat.modEq_iff_dvd' b).2 c).symm (Nat.mod_eq_of_lt a)
