import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R2.H2: a subset of S has at most as many elements as S.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
