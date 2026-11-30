import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace Proof101R2H1R1H1R3H2R2H2R2H1

theorem h1 : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 := by
  intro A B h
  exact Finset.card_union_of_disjoint h

end Proof101R2H1R1H1R3H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 :=
  Proof101R2H1R1H1R3H2R2H2R2H1.h1
