import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W18P_Erdos396_R3H2R1H2R1H2R1H2R1H2

open Finset
open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n k p hkn hnp
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i < k + 1 := Finset.mem_range.mp hi
  exact padicValNat.eq_zero_of_not_dvd fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0 < n - i) hd
    omega

end W18P_Erdos396_R3H2R1H2R1H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  W18P_Erdos396_R3H2R1H2R1H2R1H2R1H2.sol
