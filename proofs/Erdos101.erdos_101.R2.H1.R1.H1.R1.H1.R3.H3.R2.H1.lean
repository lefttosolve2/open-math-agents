import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H3.R2
-- Credit: @synrize
-- H1 := forall W1 W2 W3 : Finset (R x R), Disjoint W1 W2 -> Disjoint W1 W3 -> Disjoint W2 W3
--       -> (W1 u W2 u W3).card = W1.card + W2.card + W3.card
--
-- Pure Finset bookkeeping: split the triple union as `(W1 u W2) u W3`; both pieces are
-- disjoint, so apply `Finset.card_union_of_disjoint` twice.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr (And.intro h13 h23)),
    Finset.card_union_of_disjoint h12]
