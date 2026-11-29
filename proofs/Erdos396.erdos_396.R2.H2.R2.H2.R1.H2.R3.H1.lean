import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro n p i hi hdvd
  exact le_trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hdvd) (Nat.sub_le n i)
