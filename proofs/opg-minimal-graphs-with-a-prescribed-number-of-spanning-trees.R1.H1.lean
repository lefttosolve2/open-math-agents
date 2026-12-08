import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

/-! Joining two graphs by a bridge multiplies their spanning-tree counts.

For `n ≥ 3` the cycle `cycleGraph n` has exactly `n` spanning trees: a spanning tree has `n - 1`
of the `n` edges, so it is the cycle minus one edge, and conversely deleting one edge leaves a
connected graph (every edge lies on the cycle, so no edge is a bridge) with `n - 1` edges. So
`α n` is attained for `n ≥ 3`.

Take `G` on `Fin (α d)` and `H` on `Fin (α q)` with `d` and `q` spanning trees and join them by
one bridge edge. A spanning tree of the join contains the bridge (otherwise no edge crosses
between the two sides), and its restrictions to the two sides are spanning trees of `G` and `H`
(acyclic as induced subgraphs, connected by retracting the other side onto the bridge vertex).
Conversely two spanning trees together with the bridge form a spanning tree (connected, with the
right number of edges). Hence the join, on `α d + α q` vertices, has `d * q` spanning trees, and
`α (d * q) ≤ α d + α q`. Spanning trees are counted as subgraphs; this is the same count as edge
sets, and it does not change under relabelling the vertices. -/

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees SimpleGraph

namespace OPGSpanningTreeBridge

/-- Spanning trees of `G`, as subgraphs. -/
def spTrees {V : Type*} (G : SimpleGraph V) : Set (SimpleGraph V) := {F | F ≤ G ∧ F.IsTree}

/-- Counting edge sets of spanning trees is counting spanning-tree subgraphs. -/
theorem ncard_edge_trees {V : Type*} (G : SimpleGraph V) :
    {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree}.ncard = (spTrees G).ncard := by
  have h : {T : Set (Sym2 V) | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree} =
      SimpleGraph.edgeSet '' spTrees G := by
    ext T
    constructor
    · rintro ⟨hT, htree⟩
      refine ⟨fromEdgeSet T, ⟨?_, htree⟩, ?_⟩
      · rw [fromEdgeSet_le]
        exact Set.sdiff_subset.trans hT
      · rw [edgeSet_fromEdgeSet]
        ext e
        exact ⟨fun he => he.1, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (hT he)⟩⟩
    · rintro ⟨F, ⟨hle, htree⟩, rfl⟩
      exact ⟨edgeSet_subset_edgeSet.mpr hle, by rwa [fromEdgeSet_edgeSet]⟩
  rw [h, Set.ncard_image_of_injective _ edgeSet_injective]

/-- Spanning-tree counts do not change under relabelling the vertices. -/
theorem ncard_trees_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) :
    (spTrees (G.comap e)).ncard = (spTrees G).ncard := by
  have h : spTrees (G.comap e) = SimpleGraph.comap e '' spTrees G := by
    ext F
    constructor
    · rintro ⟨hle, htree⟩
      refine ⟨F.comap e.symm, ⟨fun u v huv => ?_, (Iso.comap e.symm F).isTree_iff.mpr htree⟩, ?_⟩
      · simpa using hle (show F.Adj (e.symm u) (e.symm v) from huv)
      · ext u v
        simp
    · rintro ⟨F, ⟨hle, htree⟩, rfl⟩
      exact ⟨fun u v huv => hle huv, (Iso.comap e F).isTree_iff.mpr htree⟩
  rw [h, Set.ncard_image_of_injective _ ?_]
  intro F₁ F₂ h12
  ext u v
  simpa using congrArg (fun F : SimpleGraph V => (F.comap e.symm).Adj u v) h12

/-- A map sending adjacent vertices to equal or adjacent vertices preserves reachability. -/
theorem reachable_of_weak {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → f u = f v ∨ G'.Adj (f u) (f v)) {u v : V} (h : G.Reachable u v) :
    G'.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    rcases hf _ _ hadj with h | h
    · rw [h]
      exact ih
    · exact h.reachable.trans ih

/-- The cycle on `n ≥ 3` vertices has exactly `n` spanning trees. -/
theorem ncard_trees_cycle (n : ℕ) (hn : 3 ≤ n) : (spTrees (cycleGraph n)).ncard = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcardE : (cycleGraph (m + 3)).edgeSet.ncard = m + 3 := by
    have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at h
    omega
  have hmem : ∀ e ∈ (cycleGraph (m + 3)).edgeSet, e ∈ (cycleGraph.cycle m).edges := by
    intro e he
    have hsub : {x | x ∈ (cycleGraph.cycle m).edges} ⊆ (cycleGraph (m + 3)).edgeSet :=
      fun x hx => (cycleGraph.cycle m).edges_subset_edgeSet hx
    have hcard : {x | x ∈ (cycleGraph.cycle m).edges}.ncard = m + 3 := by
      rw [← List.coe_toFinset, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup cycleGraph.isCycle_cycle.edges_nodup, Walk.length_edges,
        cycleGraph.length_cycle]
    have heq := Set.eq_of_subset_of_ncard_le hsub (by omega)
    rw [← heq] at he
    exact he
  have himage : spTrees (cycleGraph (m + 3)) =
      (fun e => (cycleGraph (m + 3)).deleteEdges {e}) '' (cycleGraph (m + 3)).edgeSet := by
    ext F
    constructor
    · rintro ⟨hle, htree⟩
      have hFsub : F.edgeSet ⊆ (cycleGraph (m + 3)).edgeSet := edgeSet_subset_edgeSet.mpr hle
      have hFcard : F.edgeSet.ncard + 1 = m + 3 := by
        have := (isTree_iff_connected_and_card.mp htree).2
        rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      have hdiff : ((cycleGraph (m + 3)).edgeSet \ F.edgeSet).ncard = 1 := by
        rw [Set.ncard_sdiff hFsub]
        omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hdiff
      have heC : e ∈ (cycleGraph (m + 3)).edgeSet := by
        have : e ∈ (cycleGraph (m + 3)).edgeSet \ F.edgeSet := by
          rw [he]
          exact Set.mem_singleton e
        exact this.1
      refine ⟨e, heC, ?_⟩
      apply edgeSet_injective
      show ((cycleGraph (m + 3)).deleteEdges {e}).edgeSet = F.edgeSet
      rw [edgeSet_deleteEdges, ← he, Set.sdiff_sdiff_cancel_left hFsub]
    · rintro ⟨e, he, rfl⟩
      show (cycleGraph (m + 3)).deleteEdges {e} ∈ spTrees (cycleGraph (m + 3))
      refine ⟨deleteEdges_le _, ?_⟩
      rw [isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · induction e with
        | h x y =>
          have hconn : (cycleGraph (m + 3)).Connected := cycleGraph_connected
          refine hconn.connected_delete_edge_of_not_isBridge fun hb => ?_
          exact (isBridge_iff_forall_cycle_notMem he).mp hb (cycleGraph.cycle m)
            cycleGraph.isCycle_cycle (hmem _ he)
      · rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, Nat.card_eq_fintype_card, Fintype.card_fin,
          Set.ncard_sdiff_singleton_add_one he, hcardE]
  rw [himage, Set.InjOn.ncard_image, hcardE]
  intro e he e' he' h
  by_contra hne
  have h' : (cycleGraph (m + 3)).edgeSet \ {e} = (cycleGraph (m + 3)).edgeSet \ {e'} := by
    rw [← edgeSet_deleteEdges, ← edgeSet_deleteEdges]
    exact congrArg SimpleGraph.edgeSet h
  have hmem' : e ∈ (cycleGraph (m + 3)).edgeSet \ {e'} := ⟨he, hne⟩
  rw [← h'] at hmem'
  exact hmem'.2 (Set.mem_singleton e)

/-- Two graphs joined by the bridge edge between `x₀` and `y₀`. -/
def bridgeJoin {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) (x₀ : A) (y₀ : B) :
    SimpleGraph (A ⊕ B) :=
  G.sum H ⊔ edge (Sum.inl x₀) (Sum.inr y₀)

section adjacency

variable {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {x₀ : A} {y₀ : B}

theorem join_inl_inl {a a' : A} :
    (bridgeJoin G H x₀ y₀).Adj (Sum.inl a) (Sum.inl a') ↔ G.Adj a a' := by
  simp [bridgeJoin, edge_adj]

theorem join_inr_inr {b b' : B} :
    (bridgeJoin G H x₀ y₀).Adj (Sum.inr b) (Sum.inr b') ↔ H.Adj b b' := by
  simp [bridgeJoin, edge_adj]

theorem join_inl_inr {a : A} {b : B} :
    (bridgeJoin G H x₀ y₀).Adj (Sum.inl a) (Sum.inr b) ↔ a = x₀ ∧ b = y₀ := by
  simp [bridgeJoin, edge_adj]

theorem join_inr_inl {a : A} {b : B} :
    (bridgeJoin G H x₀ y₀).Adj (Sum.inr b) (Sum.inl a) ↔ a = x₀ ∧ b = y₀ := by
  rw [adj_comm]
  exact join_inl_inr

end adjacency

/-- Spanning trees of a bridge join are pairs of spanning trees of the two sides. -/
theorem ncard_trees_join {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph A) (H : SimpleGraph B) (x₀ : A) (y₀ : B) :
    (spTrees (bridgeJoin G H x₀ y₀)).ncard = (spTrees G).ncard * (spTrees H).ncard := by
  have hinj : Function.Injective
      (fun p : SimpleGraph A × SimpleGraph B => bridgeJoin p.1 p.2 x₀ y₀) := by
    rintro ⟨F₁, F₂⟩ ⟨F₁', F₂'⟩ h
    have h' : bridgeJoin F₁ F₂ x₀ y₀ = bridgeJoin F₁' F₂' x₀ y₀ := h
    have e₁ : F₁ = F₁' := by
      ext a a'
      have := congrArg (fun F : SimpleGraph (A ⊕ B) => F.Adj (Sum.inl a) (Sum.inl a')) h'
      simp only [join_inl_inl] at this
      exact Iff.of_eq this
    have e₂ : F₂ = F₂' := by
      ext b b'
      have := congrArg (fun F : SimpleGraph (A ⊕ B) => F.Adj (Sum.inr b) (Sum.inr b')) h'
      simp only [join_inr_inr] at this
      exact Iff.of_eq this
    rw [e₁, e₂]
  have himage : spTrees (bridgeJoin G H x₀ y₀) =
      (fun p : SimpleGraph A × SimpleGraph B => bridgeJoin p.1 p.2 x₀ y₀) ''
        (spTrees G ×ˢ spTrees H) := by
    ext F
    constructor
    · rintro ⟨hle, htree⟩
      have hbr : F.Adj (Sum.inl x₀) (Sum.inr y₀) := by
        by_contra hno
        have hf : ∀ u v, F.Adj u v → Sum.isLeft u = Sum.isLeft v ∨
            (⊥ : SimpleGraph Bool).Adj (Sum.isLeft u) (Sum.isLeft v) := by
          rintro (a | b) (a' | b') huv
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := join_inl_inr.mp (hle huv)
            exact absurd huv hno
          · obtain ⟨rfl, rfl⟩ := join_inr_inl.mp (hle huv)
            exact absurd huv.symm hno
          · exact Or.inl rfl
        have := reachable_of_weak Sum.isLeft hf (htree.connected (Sum.inl x₀) (Sum.inr y₀))
        rw [reachable_bot] at this
        simp at this
      refine ⟨(F.comap Sum.inl, F.comap Sum.inr), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · intro a a' h
        exact join_inl_inl.mp (hle h)
      · have : Nonempty A := ⟨x₀⟩
        refine ⟨⟨fun a a' => ?_⟩, htree.isAcyclic.of_comap Function.Embedding.inl⟩
        have hf : ∀ u v, F.Adj u v →
            Sum.elim id (fun _ => x₀) u = Sum.elim id (fun _ => x₀) v ∨
            (F.comap Sum.inl).Adj (Sum.elim id (fun _ => x₀) u) (Sum.elim id (fun _ => x₀) v) := by
          rintro (a | b) (a' | b') huv
          · exact Or.inr huv
          · obtain ⟨rfl, rfl⟩ := join_inl_inr.mp (hle huv)
            exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := join_inr_inl.mp (hle huv)
            exact Or.inl rfl
          · exact Or.inl rfl
        exact reachable_of_weak _ hf (htree.connected (Sum.inl a) (Sum.inl a'))
      · intro b b' h
        exact join_inr_inr.mp (hle h)
      · have : Nonempty B := ⟨y₀⟩
        refine ⟨⟨fun b b' => ?_⟩, htree.isAcyclic.of_comap Function.Embedding.inr⟩
        have hf : ∀ u v, F.Adj u v →
            Sum.elim (fun _ => y₀) id u = Sum.elim (fun _ => y₀) id v ∨
            (F.comap Sum.inr).Adj (Sum.elim (fun _ => y₀) id u) (Sum.elim (fun _ => y₀) id v) := by
          rintro (a | b) (a' | b') huv
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := join_inl_inr.mp (hle huv)
            exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := join_inr_inl.mp (hle huv)
            exact Or.inl rfl
          · exact Or.inr huv
        exact reachable_of_weak _ hf (htree.connected (Sum.inr b) (Sum.inr b'))
      · show bridgeJoin (F.comap Sum.inl) (F.comap Sum.inr) x₀ y₀ = F
        ext u v
        rcases u with a | b <;> rcases v with a' | b'
        · exact join_inl_inl
        · rw [join_inl_inr]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact hbr
          · intro h
            exact join_inl_inr.mp (hle h)
        · rw [join_inr_inl]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact hbr.symm
          · intro h
            exact join_inr_inl.mp (hle h)
        · exact join_inr_inr
    · rintro ⟨⟨F₁, F₂⟩, ⟨⟨hle₁, htree₁⟩, ⟨hle₂, htree₂⟩⟩, rfl⟩
      show bridgeJoin F₁ F₂ x₀ y₀ ∈ spTrees (bridgeJoin G H x₀ y₀)
      refine ⟨?_, ?_⟩
      · intro u v h
        rcases u with a | b <;> rcases v with a' | b'
        · exact join_inl_inl.mpr (hle₁ (join_inl_inl.mp h))
        · exact join_inl_inr.mpr (join_inl_inr.mp h)
        · exact join_inr_inl.mpr (join_inr_inl.mp h)
        · exact join_inr_inr.mpr (hle₂ (join_inr_inr.mp h))
      · rw [isTree_iff_connected_and_card]
        refine ⟨Connected.sum_sup_edge htree₁.connected htree₂.connected, ?_⟩
        have c₁ : Nat.card F₁.edgeSet + 1 = Nat.card A :=
          (isTree_iff_connected_and_card.mp htree₁).2
        have c₂ : Nat.card F₂.edgeSet + 1 = Nat.card B :=
          (isTree_iff_connected_and_card.mp htree₂).2
        have hE : (bridgeJoin F₁ F₂ x₀ y₀).edgeSet =
            (F₁.sum F₂).edgeSet ∪ {s(Sum.inl x₀, Sum.inr y₀)} := by
          rw [bridgeJoin, edgeSet_sup, edgeSet_edge_of_ne Sum.inl_ne_inr]
        have hdisj : Disjoint (F₁.sum F₂).edgeSet {s(Sum.inl x₀, Sum.inr y₀)} := by
          rw [Set.disjoint_singleton_right, mem_edgeSet]
          exact not_adj_sum_inl_inr _ _
        have hsum : Nat.card (F₁.sum F₂).edgeSet = Nat.card F₁.edgeSet + Nat.card F₂.edgeSet := by
          rw [Nat.card_congr edgeSetSumEquiv, Nat.card_sum]
        rw [hE, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj, Set.ncard_singleton,
          ← Nat.card_coe_set_eq, hsum, Nat.card_sum]
        omega
  rw [himage, Set.ncard_image_of_injective _ hinj, Set.ncard_prod]

end OPGSpanningTreeBridge

open OPGSpanningTreeBridge in
/-- Realize `d` and `q` minimally, join the two graphs by a bridge, and count. -/
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro d q hd hq
  have hreal : ∀ n, 3 ≤ n → ∃ G : SimpleGraph (Fin (α n)), (spTrees G).ncard = n := by
    intro n hn
    have hne : {k | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = n}.Nonempty :=
      ⟨n, cycleGraph n, by rw [numSpanningTrees, ncard_edge_trees, ncard_trees_cycle n hn]⟩
    have hmem : ∃ G : SimpleGraph (Fin (α n)), numSpanningTrees G = n := Nat.sInf_mem hne
    obtain ⟨G, hG⟩ := hmem
    refine ⟨G, ?_⟩
    rw [← ncard_edge_trees]
    exact hG
  obtain ⟨G, hG⟩ := hreal d hd
  obtain ⟨H, hH⟩ := hreal q hq
  have hvert : ∀ {k : ℕ} (G : SimpleGraph (Fin k)), (spTrees G).ncard ≠ 0 → Nonempty (Fin k) := by
    intro k G h
    obtain ⟨F, -, hF⟩ := Set.nonempty_of_ncard_ne_zero h
    exact hF.connected.nonempty
  obtain ⟨x₀⟩ := hvert G (by omega)
  obtain ⟨y₀⟩ := hvert H (by omega)
  apply Nat.sInf_le
  refine ⟨(bridgeJoin G H x₀ y₀).comap finSumFinEquiv.symm, ?_⟩
  rw [numSpanningTrees, ncard_edge_trees, ncard_trees_comap, ncard_trees_join, hG, hH]
