import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro B p d hdp hge
  have hlt : p * (p + d) < 2 * p ^ 2 := by nlinarith
  have hsq : B ^ 2 < p ^ 2 := by nlinarith
  nlinarith
