import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro p m _ hndvd
  exact padicValNat.eq_zero_of_not_dvd hndvd
