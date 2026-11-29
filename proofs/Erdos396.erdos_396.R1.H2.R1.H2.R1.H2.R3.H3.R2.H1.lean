import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W18P_Erdos396_R1H2R1H2R1H2R3H3R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2.H1 := by
  intro p n a hp _ha hle
  have hmod : n % p ^ a ≤ n := Nat.mod_le n (p ^ a)
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)

end W18P_Erdos396_R1H2R1H2R1H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2.H1 :=
  W18P_Erdos396_R1H2R1H2R1H2R3H3R2H1.sol
