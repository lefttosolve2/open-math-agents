import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1.H3 :=
  fun _ _ _ h => Nat.factorization_eq_zero_of_not_dvd h
