import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H4.R1.H1

Credit: @DPS0340
-/

namespace W20P_Erdos396_R3H2R3H2R1H2R3H2R3H4R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R1.H1 := by
  intro k t p hp hle
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) (k + 1)) t

end W20P_Erdos396_R3H2R3H2R1H2R3H2R3H4R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R1.H1 :=
  W20P_Erdos396_R3H2R3H2R1H2R3H2R3H4R1H1.sol
