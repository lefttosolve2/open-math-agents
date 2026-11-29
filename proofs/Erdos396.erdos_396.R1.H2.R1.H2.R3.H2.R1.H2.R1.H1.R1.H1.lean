import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W23P_Erdos396_R1H2R1H2R3H2R1H2R1H1R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro p m hp hdvd hle
  obtain ⟨q, rfl⟩ := hdvd
  rw [sq, Nat.mul_mod_mul_left] at hle
  rw [Nat.mul_div_cancel_left _ hp]
  nlinarith

end W23P_Erdos396_R1H2R1H2R3H2R1H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 :=
  W23P_Erdos396_R1H2R1H2R3H2R1H2R1H1R1H1.sol
