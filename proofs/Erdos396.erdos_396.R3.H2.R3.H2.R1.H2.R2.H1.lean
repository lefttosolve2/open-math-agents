import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro n k p hkn hnp
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hndvd : ¬ p ∣ n - i := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < n - i) hdvd
    omega
  exact padicValNat.eq_zero_of_not_dvd hndvd
