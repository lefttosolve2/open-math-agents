import OMAReductions.R_oeis_a261302_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a261302_R1_H1_R1.H2 := by
  intro n hn ha
  exact OMA.R_oeis_a261302_R1.candidate_step n hn ha
