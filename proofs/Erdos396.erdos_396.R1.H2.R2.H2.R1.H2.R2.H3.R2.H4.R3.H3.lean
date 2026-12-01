import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3
-- Credit: @samshapley
-- A prime that does not divide m has exponent zero in the factorization of m.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H3 := by
  intro p m _ h
  exact Nat.factorization_eq_zero_of_not_dvd h
