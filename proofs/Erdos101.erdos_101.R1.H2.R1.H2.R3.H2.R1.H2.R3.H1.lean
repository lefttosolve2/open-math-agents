import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3.H1 :=
  fun _ hirr hdeg => ⟨hirr.ne_zero, by omega⟩
