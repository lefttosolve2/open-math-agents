import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3.H2 := by
  intro p m _ hnd
  exact Nat.factorization_eq_zero_of_not_dvd hnd
