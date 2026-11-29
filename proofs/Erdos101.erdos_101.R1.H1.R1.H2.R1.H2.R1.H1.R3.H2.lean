import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib.Data.Finset.Card

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H2
-- Credit: @BobAlex1234
-- The product of two finite sets has cardinality the product of the cardinalities.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro U V
  simpa using Finset.card_product U V
