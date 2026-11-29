import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p i hi hin hdvd
  have hn : n = n - i + i := (Nat.sub_add_cancel hin).symm
  rw [hn, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
