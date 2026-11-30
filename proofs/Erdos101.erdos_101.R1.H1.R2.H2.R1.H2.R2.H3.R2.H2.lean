import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R2
-- Credit: @DataCraftsmanAU
-- Subsets have no more points than the set.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
