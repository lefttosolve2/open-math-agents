import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1
-- Credit: @hermes
--
-- Two conjuncts. The point-side total is the same incidence sum read the other way
-- (bipartite double count). The pencil bound is the ancestor lemma
-- OMA.R_Erdos101_erdos_101_R1.pencil_bound: each four-point line through p contributes
-- three other points of S, and distinct such lines have disjoint sets of those points.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro S A hA hsum
  refine ⟨?_, ?_⟩
  · have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    exact hcount.symm.trans hsum
  · intro p hp
    exact OMA.R_Erdos101_erdos_101_R1.pencil_bound hA hp
