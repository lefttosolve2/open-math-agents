import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H2 := by
  intro p e
  exact Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_left (Nat.gcd_dvd_right (1 + p ^ e) (p ^ e))).mp
      (Nat.gcd_dvd_left (1 + p ^ e) (p ^ e)))
