import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

-- Credit: @dogaozden

theorem OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H1_holds : OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H1 := by
  intro V _ G _ hdeg
  classical
  haveI : Fintype V := Fintype.ofFinite V
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v, G.degree v ≤ ∑ _v : V, 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
    exact hdeg v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hE, Nat.card_eq_fintype_card]
  omega
