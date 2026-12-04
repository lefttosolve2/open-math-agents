import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1.H2 := by
  intro V G v _
  exact OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree G v
