import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

-- Step wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1.H1: hypothesis H1 of reduction wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1
-- Credit: @benfavre
-- H1 := ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G →     (∀ v, (G.neighborSet v).ncard ≤ 2) →     G.edgeSet.ncard ≤ Nat.card V

theorem OMA.solution : OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H1 := by
  intro V _ G _ hdeg
  classical
  letI : Fintype V := Fintype.ofFinite V
  have hd : ∀ v, G.degree v ≤ 2 := by
    intro v
    have h := hdeg v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact h
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v, G.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum (fun v _ => hd v)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [Set.ncard_eq_toFinset_card' G.edgeSet, Nat.card_eq_fintype_card]
  rw [show G.edgeSet.toFinset = G.edgeFinset from by ext; simp]
  omega
