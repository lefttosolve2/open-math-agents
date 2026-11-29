import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @trnorga
-- H2 := forall U V : Finset (EuclideanSpace R (Fin 2)), (U x-V).card = U.card * V.card

/-- The cardinality of a Cartesian product of finsets is the product of the cardinalities. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro U V
  exact Finset.card_product U V
