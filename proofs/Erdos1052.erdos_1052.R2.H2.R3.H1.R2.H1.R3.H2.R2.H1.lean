import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1
  intro m D hD
  apply Nat.coprime_of_dvd
  intro k hk hkm hkD
  have h1 : k ≤ D := (Nat.Prime.dvd_factorial hk).mp hkD
  have h2 : m.minFac ≤ k := Nat.minFac_le_of_dvd hk.two_le hkm
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2_H1.leaf
