import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace Proof101R2H1R1H1R3H2R2H2R3H1

theorem h1 : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R3.H1 := by
  intro I f M hM
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hM
    _ = M * I.card := by simp [mul_comm]

end Proof101R2H1R1H1R3H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R3.H1 :=
  Proof101R2H1R1H1R3H2R2H2R3H1.h1
