import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3.H3.R1.H1

Credit: @DPS0340
-/

namespace W20P_Erdos396_R2H2R3H2R3H2R1H2R3H3R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3_H3_R1.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hn : n = p * k + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]

end W20P_Erdos396_R2H2R3H2R3H2R1H2R3H3R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3_H3_R1.H1 :=
  W20P_Erdos396_R2H2R3H2R3H2R1H2R3H3R1H1.sol
