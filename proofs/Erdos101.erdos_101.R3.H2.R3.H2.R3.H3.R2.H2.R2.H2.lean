import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H2.R2
-- Credit: @brunopjacob

/-! A subset of a finite set has at most as many elements. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R2.H2 :=
  fun _ _ _ _ hX hY hZ => ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩
