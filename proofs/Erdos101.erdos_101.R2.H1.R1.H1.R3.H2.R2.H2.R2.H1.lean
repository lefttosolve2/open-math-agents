import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2
-- Credit: @synrize
-- H1 := ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card
--
-- Pure Finset bookkeeping: the cardinality of a union of two disjoint finite sets is the
-- sum of the cardinalities.  This is `Finset.card_union_of_disjoint` verbatim.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 := by
  intro A B hAB
  exact Finset.card_union_of_disjoint hAB
