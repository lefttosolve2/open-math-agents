import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h1 : c • (b - a) = 0 := by
    simpa using h
  rcases smul_eq_zero.mp h1 with hc0 | hba
  · exact hc hc0
  · exact hab (sub_eq_zero.mp hba).symm
