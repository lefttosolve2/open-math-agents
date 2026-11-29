import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3.H2
-- Credit: @vantawhiteout
-- H2 := ∀ U V : Finset (EuclideanSpace ℝ (Fin 2)), (U ×ˢ V).card = U.card * V.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro U V
  exact Finset.card_product U V
