import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace Proof101R2H1R1H1R3H2R2H2R2H2

theorem h2 : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k hk
  calc k * I.card = ∑ _i ∈ I, k := by simp [mul_comm]
    _ ≤ ∑ i ∈ I, f i := Finset.sum_le_sum hk

end Proof101R2H1R1H1R3H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 :=
  Proof101R2H1R1H1R3H2R2H2R2H2.h2
