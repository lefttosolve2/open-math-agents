import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H2 := by
  intro F hFi h2
  exact ⟨hFi.ne_zero, by omega⟩
