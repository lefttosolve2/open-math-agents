import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 s1 t hh ht
  calc
    (1 - t) * h3 = h3 - t * h3 := by ring
    _ = h3 - s1 * h2 := by rw [ht]
    _ = (1 - s1) * h1 + s1 * h2 - s1 * h2 := by rw [hh]
    _ = (1 - s1) * h1 := by ring
