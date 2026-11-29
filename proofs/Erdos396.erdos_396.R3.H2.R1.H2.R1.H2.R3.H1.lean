import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro n k p hndvd
  refine Finset.sum_eq_zero fun i hi => ?_
  exact padicValNat.eq_zero_of_not_dvd (hndvd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
