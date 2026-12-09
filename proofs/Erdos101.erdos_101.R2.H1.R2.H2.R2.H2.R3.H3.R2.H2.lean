import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3.H3.R2
-- Credit: @dogaozden

open EuclideanGeometry 
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R2.H2
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
