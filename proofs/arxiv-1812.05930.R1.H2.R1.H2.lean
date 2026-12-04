import OMAReductions.R_arxiv_1812_05930_R1_H2_R1

open OMA.S_arxiv_1812_05930

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1_H2_R1.H2 := by
  intro n G _ a b hab
  classical
  have hUnion : incidentBlock G s(a, b) = G.incidenceFinset a ∪ G.incidenceFinset b := by
    ext e
    simp only [incidentBlock, edges, Finset.mem_filter, ← Finset.nonempty_iff_ne_empty,
      Finset.Nonempty, Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff,
      Finset.mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
      Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset, or_and_right, exists_or,
      exists_eq_left, and_or_left]
  have hInter : G.incidenceFinset a ∩ G.incidenceFinset b = {s(a, b)} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_inter, SimpleGraph.coe_incidenceFinset, Finset.coe_singleton]
      using G.incidenceSet_inter_incidenceSet_of_adj hab
  simpa only [hUnion, hInter, Finset.card_singleton, SimpleGraph.card_incidenceFinset_eq_degree]
    using Finset.card_union_add_card_inter (G.incidenceFinset a) (G.incidenceFinset b)
