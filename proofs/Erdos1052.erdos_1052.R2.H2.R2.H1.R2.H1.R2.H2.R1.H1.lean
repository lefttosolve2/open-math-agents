import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace ProofR2H2R2H1R2H1R2H2R1H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H1 := by
  intro p e
  simpa [add_comm] using Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p ^ e))

end ProofR2H2R2H1R2H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H1 :=
  ProofR2H2R2H1R2H1R2H2R1H1.h1
