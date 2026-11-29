import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1.H1 := by
  intro p e
  exact Nat.coprime_of_dvd fun l hl h1 h2 => hl.not_dvd_one ((Nat.dvd_add_left h2).mp h1)
