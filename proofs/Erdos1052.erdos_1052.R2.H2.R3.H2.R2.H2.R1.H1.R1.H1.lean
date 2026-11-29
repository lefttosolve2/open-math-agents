import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R1H1R1H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro p e
  simpa [add_comm] using Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p ^ e))

end Proof1052R2H2R3H2R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H1 :=
  Proof1052R2H2R3H2R2H2R1H1R1H1.h1
