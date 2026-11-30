import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2
-- Credit: @synrize
-- H1 := ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card
--
-- Pure Finset bookkeeping: split the triple union as `(W1 ∪ W2) ∪ W3`; both pieces are
-- disjoint, so apply `Finset.card_union_of_disjoint` twice.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
