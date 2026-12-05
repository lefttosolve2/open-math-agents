import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H1: the cardinality of a disjoint union.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 := by
  intro A B h
  exact Finset.card_union_of_disjoint h
