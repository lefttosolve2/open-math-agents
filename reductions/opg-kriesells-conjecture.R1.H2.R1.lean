import OMAReductions.R_opg_kriesells_conjecture_R1

-- Reduction opg-kriesells-conjecture.R1.H2.R1 of step opg-kriesells-conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_kriesells_conjecture_R1_H2_R1

open OMA.S_opg_kriesells_conjecture

private lemma pathSubgraph_isTree {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.toSubgraph.coe.IsTree := by
  classical
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨p.toSubgraph_connected.coe, ?_⟩
  have hverts : p.toSubgraph.verts = (p.support.toFinset : Set V) := by
    ext x
    simp
  have hedges : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e
    simp
  have hinj : Function.Injective (Sym2.map (Subtype.val : p.toSubgraph.verts → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hcard := Set.ncard_image_of_injective p.toSubgraph.coe.edgeSet hinj
  rw [p.toSubgraph.image_coe_edgeSet_coe, hedges, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges] at hcard
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hcard, hverts, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.support_nodup, p.length_support]

/-- The spanning case on graphs with at least three vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 3 ≤ k →
    (∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w) →
    (∀ u v : V, HasEdgeDisjointPaths G u v (2 * k)) →
    ∃ H : Fin k → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ (H i).verts = Set.univ) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet

/-- The Steiner case with at least three terminals and a nonterminal vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V) (k : ℕ), 3 ≤ k →
    T ≠ Set.univ → (∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, u ≠ v ∧ u ≠ w ∧ v ≠ w) →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2 * k)) →
    ∃ H : Fin k → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet

theorem main : H1 → H2 → OMA.R_opg_kriesells_conjecture_R1.H2 := by
  intro hspanning hsteiner V _ G T k hk hT hpaths
  obtain ⟨u, hu⟩ := hT
  by_cases pair : ∃ v ∈ T, v ≠ u
  · obtain ⟨v, hv, hvu⟩ := pair
    by_cases triple : ∃ w ∈ T, w ≠ u ∧ w ≠ v
    · obtain ⟨w, hw, hwu, hwv⟩ := triple
      by_cases hfull : T = Set.univ
      · subst T
        obtain ⟨H, hH, hdisjoint⟩ := hspanning V G k hk ⟨u, v, w, hvu.symm, hwu.symm, hwv.symm⟩
          (fun x y => hpaths x (Set.mem_univ x) y (Set.mem_univ y))
        exact ⟨H, fun i => ⟨(hH i).1, (hH i).2.ge⟩, hdisjoint⟩
      · exact hsteiner V G T k hk hfull ⟨u, hu, v, hv, w, hw, hvu.symm, hwu.symm, hwv.symm⟩ hpaths
    · obtain ⟨P, hP, hdisjoint⟩ := hpaths u hu v hv
      let idx : Fin k → Fin (2 * k) := fun i => i.castLE (by omega)
      have hidx : Function.Injective idx := fun _ _ h =>
        Fin.ext (congrArg (fun j : Fin (2 * k) => j.val) h)
      refine ⟨fun i => (P (idx i)).toSubgraph, ?_, ?_⟩
      · intro i
        refine ⟨pathSubgraph_isTree (hP (idx i)), ?_⟩
        intro x hx
        by_cases hxu : x = u
        · exact hxu ▸ (P (idx i)).start_mem_verts_toSubgraph
        · have hxv : x = v := not_not.mp fun hxv => triple ⟨x, hx, hxu, hxv⟩
          exact hxv ▸ (P (idx i)).end_mem_verts_toSubgraph
      · intro i j hij
        refine Set.disjoint_left.mpr fun e hei hej => ?_
        exact List.disjoint_left.mp (hdisjoint _ _ (hidx.ne hij))
          ((P (idx i)).mem_edges_toSubgraph.mp hei) ((P (idx j)).mem_edges_toSubgraph.mp hej)
  · refine ⟨fun _ => G.singletonSubgraph u, ?_, ?_⟩
    · refine fun _ => ⟨SimpleGraph.IsTree.coe_singletonSubgraph G u, ?_⟩
      intro x hx
      have hxu : x = u := not_not.mp fun hxu => pair ⟨x, hx, hxu⟩
      simpa using hxu
    · simp

end OMA.R_opg_kriesells_conjecture_R1_H2_R1
