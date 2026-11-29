import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  have hik : i < k + 1 := Finset.mem_range.mp hi
  apply padicValNat.eq_zero_of_not_dvd
  intro hdvd
  have hle : p ≤ n - i := Nat.le_of_dvd (by omega) hdvd
  omega
