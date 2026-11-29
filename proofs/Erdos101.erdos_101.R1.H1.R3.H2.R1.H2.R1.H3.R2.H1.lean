import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1
  intro W f hW
  first
  | exact Finset.card_le_mul_card_image W 3 hW
  | exact Finset.card_le_mul_card_image W 3 (fun L hL => by simpa using hW L hL)

end ODStep_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := ODStep_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2_H1.leaf
