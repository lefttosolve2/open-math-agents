import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1
-- Credit: @Oceanswave
/-! Handshaking bound: `∀ v, deg(v) ≤ 2` implies `2 * |E| = ∑ deg(v) ≤ 2 * |V|`, so `|E| ≤ |V|`. -/
open scoped Classical

theorem OMA.solution :
    OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H1 := by
  intro V _ G _ hdeg
  have : Fintype V := Fintype.ofFinite V
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun v : V => G.degree v) 2 fun v _ => by
    have hv := hdeg v
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at hv
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_univ, smul_eq_mul] at hsum
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card]
  omega
