import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W15P_R2H2R1H2R1H2R1H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hp hin hdvd
  have hpos : 0 < n - i := by omega
  have hle : p ≤ n - i := Nat.le_of_dvd hpos hdvd
  exact ⟨by omega, Nat.div_pos hle hp.pos, (Nat.mul_div_cancel' hdvd).symm⟩

end W15P_R2H2R1H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  W15P_R2H2R1H2R1H2R1H2R1H1.sol
