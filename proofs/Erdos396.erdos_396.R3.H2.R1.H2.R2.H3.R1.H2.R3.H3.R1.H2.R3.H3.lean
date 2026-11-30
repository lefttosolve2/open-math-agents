import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R3.H3.R1.H2.R3.H3`

A prime that does not divide `m` occurs zero times in it: `padicValNat.eq_zero_of_not_dvd`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H3 := fun _p m _ h => padicValNat.eq_zero_of_not_dvd h
