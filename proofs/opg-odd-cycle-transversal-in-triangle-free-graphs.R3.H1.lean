import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 := by
  intro V _ G _ hc
  refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun v c _ => ?_⟩
  obtain ⟨col⟩ := hc
  have col' : (G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => finTwoEquiv (col x))
      (fun {a b} h e => col.valid ((SimpleGraph.deleteEdges_adj.1 h).1) (finTwoEquiv.injective e))
  exact (col'.even_length_iff_congr c).2 Iff.rfl
