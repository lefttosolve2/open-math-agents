import OMAReductions.R_Erdos583_erdos_583_R2

open SimpleGraph

-- Reduction Erdos583.erdos_583.R2.H1.R1 of step Erdos583.erdos_583.R2.H1
-- Credit: @zainhash
-- Normalize the requests by parity, then encode each request of one by
-- attaching a leaf. Each leaf consumes one endpoint of the augmented
-- decomposition and can increase the endpoint multiplicity of only its neighbor.

namespace OMA.R_Erdos583_erdos_583_R2_H1_R1

/-- The even-order case of Bonamy and Perrett's maximum-degree-five theorem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v ≤ 5) → Even (Fintype.card V) →
    ∃ L : List (V × V × G.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x z => Disjoint x.2.2.edgeSet z.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet ∧
      2 * L.length ≤ Fintype.card V

/-- The remaining unweighted rooted bound when the root degree and order agree in parity. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v ≤ 5) → ∀ y : V, G.degree y % 2 = Fintype.card V % 2 →
    ∃ L : List (V × V × G.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x z => Disjoint x.2.2.edgeSet z.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet ∧
      2 * L.length ≤ Fintype.card V + 1 ∧
      2 * L.length + 1 ≤ Fintype.card V + L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y))

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R2.H1 := by
  intro ordinary rooted k G hDec hk hConnected _hDelete _hEven _hLarge _hSeries hMax y t ht
  classical

  let Piece {V : Type} (G : SimpleGraph V) := V × V × G.Subgraph

  let PathList {V : Type} (G : SimpleGraph V) (L : List (Piece G)) : Prop :=
    (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
    L.Pairwise (fun x z => Disjoint x.2.2.edgeSet z.2.2.edgeSet) ∧
    (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet

  let endCount {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (L : List (Piece G)) (v : V) : ℕ :=
    L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))

  let error {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (L : List (Piece G)) (y : V) (t : V → ℕ) : ℕ :=
    ∑ v ∈ Finset.univ.erase y, Int.natAbs ((endCount L v : ℤ) - (t v : ℤ))

  have card_neighbors_on_paths {V : Type} [Fintype V] {G : SimpleGraph V}
      (L : List (Piece G)) (v : V)
      (hdis : L.Pairwise (fun x z => Disjoint x.2.2.edgeSet z.2.2.edgeSet)) :
      ((Finset.univ : Finset V).filter (fun w => ∃ x ∈ L, x.2.2.Adj v w)).card =
        (L.map (fun x => ((Finset.univ : Finset V).filter (x.2.2.Adj v)).card)).sum := by
    classical
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.pairwise_cons] at hdis
      let A : Finset V := Finset.univ.filter (p.2.2.Adj v)
      let C : Finset V := Finset.univ.filter (fun w => ∃ x ∈ L, x.2.2.Adj v w)
      have hunion :
          Finset.univ.filter (fun w => ∃ x ∈ p :: L, x.2.2.Adj v w) = A ∪ C := by
        ext w
        simp [A, C, List.mem_cons, or_and_right, exists_or]
      have hd : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro w hw hC
        have hpw : p.2.2.Adj v w := (Finset.mem_filter.mp hw).2
        obtain ⟨x, hx, hxw⟩ := (Finset.mem_filter.mp hC).2
        exact Set.disjoint_left.mp (hdis.1 x hx) (Subgraph.mem_edgeSet.mpr hpw)
          (Subgraph.mem_edgeSet.mpr hxw)
      rw [hunion, Finset.card_union_of_disjoint hd, List.map_cons, List.sum_cons, ← ih hdis.2]

  have path_neighbors_mod_two {V : Type} [Fintype V] {G : SimpleGraph V}
      {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (v : V) :
      ((Finset.univ : Finset V).filter (p.toSubgraph.Adj v)).card ≡
        (if a = v ∨ b = v then 1 else 0) [MOD 2] := by
    classical
    have hcard : ((Finset.univ : Finset V).filter (p.toSubgraph.Adj v)).card =
        (p.toSubgraph.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp [Subgraph.mem_neighborSet]
    rw [hcard]
    by_cases hva : v = a
    · subst v
      rw [hp.neighborSet_toSubgraph_startpoint (fun h => hab (Walk.Nil.eq h))]
      simp [Nat.ModEq]
    by_cases hvb : v = b
    · subst v
      rw [hp.neighborSet_toSubgraph_endpoint (fun h => hab (Walk.Nil.eq h))]
      simp [Nat.ModEq]
    rw [if_neg (fun h => h.elim (fun h => hva h.symm) (fun h => hvb h.symm))]
    by_cases hv : v ∈ p.support
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hva (by simp)
      have hil : i < p.length := by
        refine lt_of_le_of_ne hi ?_
        rintro rfl
        exact hvb (by simp)
      rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil]
      decide
    · have hempty : p.toSubgraph.neighborSet v = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hv (Walk.mem_support_of_adj_toSubgraph hw)
      rw [hempty, Set.ncard_empty]

  have degree_mod_two_endCount {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (Piece G)} (hL : PathList G L) (v : V) :
      G.degree v ≡ endCount L v [MOD 2] := by
    classical
    have hneighbor : G.neighborFinset v =
        Finset.univ.filter (fun w => ∃ x ∈ L, x.2.2.Adj v w) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← SimpleGraph.mem_edgeSet, ← hL.2.2]
      simp [Subgraph.mem_edgeSet]
    rw [← G.card_neighborFinset_eq_degree, hneighbor, card_neighbors_on_paths L v hL.2.1]
    have hpath := hL.1
    clear hneighbor hL
    induction L with
    | nil => simp [endCount, Nat.ModEq]
    | cons x L ih =>
      obtain ⟨hne, p, hp, heq⟩ := hpath x (by simp)
      have hx := path_neighbors_mod_two p hp hne v
      rw [heq] at hx
      have htail := ih (fun z hz => hpath z (by simp [hz]))
      rw [List.map_cons, List.sum_cons]
      have hcount : endCount (x :: L) v = (if x.1 = v ∨ x.2.1 = v then 1 else 0) + endCount L v := by
        by_cases h : x.1 = v ∨ x.2.1 = v <;> simp [endCount, h, Nat.add_comm]
      rw [hcount]
      by_cases hev : x.1 = v ∨ x.2.1 = v
      · simpa [hev] using hx.add htail
      · simpa [hev] using hx.add htail

  have sum_endCount {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {L : List (Piece G)}
      (hL : ∀ x ∈ L, x.1 ≠ x.2.1) : ∑ v, endCount L v = 2 * L.length := by
    induction L with
    | nil => simp [endCount]
    | cons x L ih =>
      have hne := hL x (by simp)
      have hx : ∀ v, endCount (x :: L) v =
          (if x.1 = v then 1 else 0) + (if x.2.1 = v then 1 else 0) + endCount L v := by
        intro v
        by_cases ha : x.1 = v
        · have hb : x.2.1 ≠ v := fun h => hne (ha.trans h.symm)
          simp [endCount, ha, hb, Nat.add_comm]
        · by_cases hb : x.2.1 = v <;> simp [endCount, ha, hb, Nat.add_comm]
      simp_rw [hx]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih (fun p hp => hL p (by simp [hp]))]
      simp [Nat.add_comm]
      omega

  have split_edges {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b v : V}
      (p : G.Walk a b) (hp : p.IsPath) (hv : v ∈ p.support) :
      Disjoint (p.takeUntil v hv).toSubgraph.edgeSet (p.dropUntil v hv).toSubgraph.edgeSet ∧
      (p.takeUntil v hv).toSubgraph.edgeSet ∪ (p.dropUntil v hv).toSubgraph.edgeSet =
        p.toSubgraph.edgeSet := by
    constructor
    · have hnodup := hp.isTrail.edges_nodup
      rw [← p.take_spec hv, Walk.edges_append, List.nodup_append] at hnodup
      rw [Set.disjoint_left]
      intro e he₁ he₂
      rw [Walk.mem_edges_toSubgraph] at he₁ he₂
      exact hnodup.2.2 e he₁ e he₂ rfl
    · ext e
      simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
      conv_rhs => rw [← p.take_spec hv, Walk.edges_append, List.mem_append]

  have split_at_unused_endpoint {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (L : List (Piece G)) (hL : PathList G L) (v : V) (hv : ∃ w, G.Adj v w)
      (hzero : endCount L v = 0) :
      ∃ L' : List (Piece G), PathList G L' ∧
        ∀ w, endCount L' w = endCount L w + (if w = v then 2 else 0) := by
    obtain ⟨adj, hv⟩ := hv
    have he : s(v, adj) ∈ G.edgeSet := by simpa only [SimpleGraph.mem_edgeSet] using hv
    rw [← hL.2.2] at he
    obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨hne, p, hp, heq⟩ := hL.1 x hx
    have hvp : v ∈ p.support := by
      rw [← heq] at he
      exact Walk.mem_support_of_adj_toSubgraph (Subgraph.mem_edgeSet.mp he)
    have hfirst : x.1 ≠ v := by
      intro h
      have : 0 < endCount L v := List.countP_pos_iff.mpr ⟨x, hx, by simp [h]⟩
      omega
    have hlast : x.2.1 ≠ v := by
      intro h
      have : 0 < endCount L v := List.countP_pos_iff.mpr ⟨x, hx, by simp [h]⟩
      omega
    let A : Piece G := (x.1, v, (p.takeUntil v hvp).toSubgraph)
    let C : Piece G := (v, x.2.1, (p.dropUntil v hvp).toSubgraph)
    obtain ⟨hdis, hunion⟩ := split_edges p hp hvp
    rw [heq] at hunion
    change A.2.2.edgeSet ∪ C.2.2.edgeSet = x.2.2.edgeSet at hunion
    have hA : A.2.2.edgeSet ⊆ x.2.2.edgeSet := by
      rw [← hunion]
      exact Set.subset_union_left
    have hC : C.2.2.edgeSet ⊆ x.2.2.edgeSet := by
      rw [← hunion]
      exact Set.subset_union_right
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
    refine ⟨pre ++ A :: C :: post, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | (rfl | rfl | hz)
        · exact hL.1 z (List.mem_append_left _ hz)
        · exact ⟨hfirst, _, hp.takeUntil hvp, rfl⟩
        · exact ⟨hlast.symm, _, hp.dropUntil hvp, rfl⟩
        · exact hL.1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      · have hh := hL.2.1
        simp only [List.pairwise_append, List.pairwise_cons] at hh ⊢
        refine ⟨hh.1, ⟨?_, ?_, hh.2.1.2⟩, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hdis
          · exact (hh.2.1.1 z hz).mono_left hA
        · exact fun z hz => (hh.2.1.1 z hz).mono_left hC
        · intro z hz w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact (hh.2.2 z hz x (by simp)).mono_right hA
          rcases List.mem_cons.mp hw with rfl | hw
          · exact (hh.2.2 z hz x (by simp)).mono_right hC
          · exact hh.2.2 z hz w (List.mem_cons_of_mem _ hw)
      · rw [← hL.2.2]
        ext e
        simp only [Set.mem_iUnion, exists_prop, List.mem_append, List.mem_cons, or_and_right, exists_or,
          exists_eq_left]
        have h := Set.ext_iff.mp hunion e
        change (e ∈ A.2.2.edgeSet ∨ e ∈ C.2.2.edgeSet) ↔ e ∈ x.2.2.edgeSet at h
        simp only [← h, or_assoc]
    · intro w
      simp only [endCount, List.countP_append, List.countP_cons, A, C]
      by_cases hw : w = v
      · subst w
        simp [hfirst, hlast]
        omega
      · have hvw : v ≠ w := Ne.symm hw
        by_cases ha : x.1 = w <;> by_cases hb : x.2.1 = w
        · exact (hne (ha.trans hb.symm)).elim
        all_goals simp [ha, hb, hvw, hw]

  have set_endpoints_of_unmarked_paths {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (L : List (Piece G)) (hL : PathList G L)
      (M : Finset V) (hM : ∀ v ∈ M, ∃ w, G.Adj v w) :
      ∃ L' : List (Piece G), PathList G L' ∧
        ∀ v, endCount L' v = if v ∈ M ∧ endCount L v = 0 then 2 else endCount L v := by
    induction M using Finset.induction_on with
    | empty =>
      exact ⟨L, hL, by simp⟩
    | @insert a M ha ih =>
      obtain ⟨L', hL', he⟩ := ih (fun v hv => hM v (Finset.mem_insert_of_mem hv))
      have hea : endCount L' a = endCount L a := by simp [he, ha]
      by_cases ha0 : endCount L a = 0
      · obtain ⟨L'', hL'', hnew⟩ := split_at_unused_endpoint L' hL' a
          (hM a (Finset.mem_insert_self a M)) (hea.trans ha0)
        refine ⟨L'', hL'', ?_⟩
        intro v
        by_cases hv : v = a
        · subst v
          simp [hnew, hea, ha0]
        · simp [hnew, hv, he]
      · refine ⟨L', hL', ?_⟩
        intro v
        by_cases hv : v = a
        · subst v
          simp [hea, ha0]
        · simp [he, hv]

  let normalizedDemand {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (t : V → ℕ) (v : V) : ℕ :=
    if Even (G.degree v) ∧ t v ≠ 0 then 1 else 0

  have lift_normalized_demand {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hpositive : ∀ v, ∃ w, G.Adj v w)
      (y : V) (t : V → ℕ) (ht : ∀ v, t v ≤ 2) (L : List (Piece G)) (hL : PathList G L) :
      ∃ L' : List (Piece G), PathList G L' ∧ endCount L' y = endCount L y ∧
        error L' y t ≤ error L y (normalizedDemand G t) := by
    let M := (Finset.univ.erase y).filter fun v => Even (G.degree v) ∧ t v = 2
    obtain ⟨L', hL', hnew⟩ := set_endpoints_of_unmarked_paths L hL M (fun v _ => hpositive v)
    have hy : y ∉ M := by simp [M]
    refine ⟨L', hL', by simp [hnew, hy], ?_⟩
    apply Finset.sum_le_sum
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hparity := degree_mod_two_endCount hL v
    have htv := ht v
    simp only [normalizedDemand, hnew, M, Finset.mem_filter, hv, true_and]
    rw [Nat.ModEq] at hparity
    simp only [Nat.even_iff]
    by_cases he : G.degree v % 2 = 0
    · have hev : endCount L v % 2 = 0 := hparity.symm.trans he
      simp only [he, true_and]
      interval_cases htv' : t v
      · simp
      · simp
      · by_cases h0 : endCount L v = 0
        · simp [h0]
        · simp [h0]
          omega
    · have hov : endCount L v % 2 = 1 := by omega
      simp [he]
      omega


  let withLeaves {V : Type} (G : SimpleGraph V) (M : Finset V) : SimpleGraph (V ⊕ ↥M) := {
    Adj := fun
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr v => u = v.val
      | .inr u, .inl v => u.val = v
      | .inr _, .inr _ => False
    symm := by
      constructor
      intro a b
      cases a <;> cases b
      · exact Adj.symm
      · exact Eq.symm
      · exact Eq.symm
      · exact id
    loopless := by
      constructor
      intro a
      cases a
      · exact G.irrefl
      · exact id
  }

  let coreHom {V : Type} (G : SimpleGraph V) (M : Finset V) : G →g withLeaves G M := {
    toFun := Sum.inl
    map_rel' h := h
  }

  have withLeaves_connected {V : Type} {G : SimpleGraph V} (M : Finset V) (hG : G.Connected) :
      (withLeaves G M).Connected := by
    have : Nonempty V := hG.nonempty
    refine { preconnected := ?_, nonempty := inferInstance }
    have hreaches (u : V ⊕ ↥M) : ∃ v : V, (withLeaves G M).Reachable u (.inl v) := by
      cases u with
      | inl v => exact ⟨v, Reachable.refl _⟩
      | inr v => exact ⟨v, Adj.reachable (show (withLeaves G M).Adj (.inr v) (.inl v.val) from rfl)⟩
    intro a b
    obtain ⟨a', ha⟩ := hreaches a
    obtain ⟨b', hb⟩ := hreaches b
    exact ha.trans (((hG a' b').map (coreHom G M)).trans hb.symm)

  have leaf_neighborSet {V : Type} (G : SimpleGraph V) (M : Finset V) (m : ↥M) :
      (withLeaves G M).neighborSet (.inr m) = {Sum.inl m.val} := by
    ext w
    cases w <;> simp [SimpleGraph.mem_neighborSet, withLeaves, eq_comm]

  have degree_leaf {V : Type} [Fintype V] (G : SimpleGraph V) (M : Finset V)
      [DecidableRel (withLeaves G M).Adj] (m : ↥M) :
      (withLeaves G M).degree (.inr m) = 1 := by
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h : (withLeaves G M).neighborFinset (.inr m) = {Sum.inl m.val} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ← SimpleGraph.mem_neighborSet, leaf_neighborSet]
      rfl
    rw [h, Finset.card_singleton]

  have degree_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : Finset V)
      [DecidableRel G.Adj] [DecidableRel (withLeaves G M).Adj] (v : V) :
      (withLeaves G M).degree (.inl v) = G.degree v + if v ∈ M then 1 else 0 := by
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    let A := (G.neighborFinset v).map (Function.Embedding.inl : V ↪ V ⊕ ↥M)
    by_cases h : v ∈ M
    · rw [if_pos h]
      have hset : (withLeaves G M).neighborFinset (.inl v) = insert (.inr ⟨v, h⟩) A := by
        ext w
        cases w with
        | inl x =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [A, withLeaves, SimpleGraph.mem_neighborFinset]
        | inr x =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [A, withLeaves, SimpleGraph.mem_neighborFinset, Subtype.ext_iff, eq_comm]
      rw [hset, Finset.card_insert_of_notMem, Finset.card_map]
      simp [A]
    · rw [if_neg h, Nat.add_zero]
      have hset : (withLeaves G M).neighborFinset (.inl v) = A := by
        ext w
        cases w with
        | inl x =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [A, withLeaves, SimpleGraph.mem_neighborFinset]
        | inr x =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [A, withLeaves, SimpleGraph.mem_neighborFinset]
          rintro rfl
          exact h x.property
      rw [hset, Finset.card_map]

  have no_interior_leaf {V : Type} [Fintype V] {G : SimpleGraph V} {M : Finset V}
      {a b : V ⊕ ↥M} {p : (withLeaves G M).Walk a b} (hp : p.IsPath) (i : ℕ)
      (hi0 : i ≠ 0) (hi : i < p.length) (m : ↥M) :
      p.getVert i ≠ .inr m := by
    intro heq
    have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi
    rw [heq] at hc
    have hle : p.toSubgraph.neighborSet (.inr m) ⊆ (withLeaves G M).neighborSet (.inr m) :=
      fun _ hw => p.toSubgraph.adj_sub hw
    rw [leaf_neighborSet] at hle
    have h := Set.ncard_le_ncard hle (Set.finite_singleton _)
    rw [hc, Set.ncard_singleton] at h
    omega

  let corePart {V : Type} (M : Finset V) : Set (V ⊕ ↥M) := Set.range Sum.inl

  let fromCore {V : Type} (G : SimpleGraph V) (M : Finset V) :
      (withLeaves G M).induce (corePart M) →g G := {
    toFun v := Classical.choose v.property
    map_rel' {a b} h := by
      have ha : Sum.inl (Classical.choose a.property) = a.val := Classical.choose_spec a.property
      have hb : Sum.inl (Classical.choose b.property) = b.val := Classical.choose_spec b.property
      change (withLeaves G M).Adj a.val b.val at h
      rw [← ha, ← hb] at h
      exact h
  }

  have support_core_of_ends {V : Type} [Fintype V] {G : SimpleGraph V} {M : Finset V}
      {a b : V} {p : (withLeaves G M).Walk (.inl a) (.inl b)} (hp : p.IsPath) :
      ∀ w ∈ p.support, w ∈ corePart M := by
    intro w hw
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    by_cases hi0 : i = 0
    · subst i
      exact ⟨a, by simp⟩
    by_cases hil : i = p.length
    · subst i
      exact ⟨b, by simp⟩
    generalize h : p.getVert i = w
    cases w with
    | inl w => exact ⟨w,rfl⟩
    | inr m => exact (no_interior_leaf hp i hi0 (lt_of_le_of_ne hi hil) m h).elim

  have coreWalk_exists {V : Type} [Fintype V] {G : SimpleGraph V} {M : Finset V}
      {a b : V} {p : (withLeaves G M).Walk (.inl a) (.inl b)} (hp : p.IsPath) :
      ∃ q : G.Walk a b, q.IsPath ∧ q.map (coreHom G M) = p := by
    let hcore := support_core_of_ends hp
    let r := p.induce (corePart M) hcore
    have hstart : fromCore G M ⟨.inl a, hcore _ p.start_mem_support⟩ = a := by
      apply Sum.inl.inj
      exact Classical.choose_spec (hcore _ p.start_mem_support)
    have hend : fromCore G M ⟨.inl b, hcore _ p.end_mem_support⟩ = b := by
      apply Sum.inl.inj
      exact Classical.choose_spec (hcore _ p.end_mem_support)
    have hmap : (coreHom G M).comp (fromCore G M) =
        (SimpleGraph.Embedding.induce (corePart M) : _).toHom := by
      ext x
      exact Classical.choose_spec x.property
    let q := (r.map (fromCore G M)).copy hstart hend
    have heq : q.map (coreHom G M) = p := by
      apply Walk.ext_support
      have hm : (r.map ((coreHom G M).comp (fromCore G M))).support = p.support := by
        rw [hmap]
        exact congrArg Walk.support (Walk.map_induce (s := corePart M) p hcore)
      simp only [q, Walk.map_copy, Walk.map_map]
      exact (Walk.support_copy _ _ _).trans hm
    refine ⟨q, ?_, heq⟩
    exact (Walk.IsPath.of_map (heq ▸ hp))

  let anchor {V : Type} {M : Finset V} : V ⊕ ↥M → V := Sum.elim id Subtype.val

  have inl_edge_ne_leaf {V : Type} {M : Finset V} (v w x : V) (m : ↥M) :
      s((Sum.inl v : V ⊕ ↥M), Sum.inl w) ≠ s(Sum.inr m, Sum.inl x) := by
    intro heq
    have h : Sum.inr m ∈ s((Sum.inl v : V ⊕ ↥M), Sum.inl w) := by
      rw [heq]
      exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff, Sum.inr_ne_inl, or_self] at h

  have inl_sym2_injective {V : Type} {M : Finset V} :
      Function.Injective (Sym2.map (Sum.inl : V → V ⊕ ↥M)) := by
    apply Function.LeftInverse.injective (g := Sym2.map anchor)
    intro e
    rw [Sym2.map_map]
    induction e using Sym2.ind with | _ u v => rfl

  have trim_from_core {V : Type} [Fintype V] {G : SimpleGraph V} {M : Finset V}
      {a : V} {b : V ⊕ ↥M} (p : (withLeaves G M).Walk (.inl a) b) (hp : p.IsPath) :
      ∃ q : G.Walk a (anchor b), q.IsPath ∧ ∀ v w : V,
        (s(Sum.inl v, Sum.inl w) ∈ p.edges ↔ s(v, w) ∈ q.edges) := by
    cases b with
    | inl b =>
      obtain ⟨q, hq, heq⟩ := coreWalk_exists hp
      refine ⟨q, hq, ?_⟩
      intro v w
      rw [← heq, Walk.edges_map]
      change Sym2.map Sum.inl s(v,w) ∈ List.map (Sym2.map Sum.inl) q.edges ↔ s(v,w) ∈ q.edges
      exact List.mem_map_of_injective (inl_sym2_injective)
    | inr m =>
      have hpr : p.reverse.IsPath := hp.reverse
      have hE (v w : V) : s((Sum.inl v : V ⊕ ↥M), Sum.inl w) ∈ p.edges ↔
          s(Sum.inl v, Sum.inl w) ∈ p.reverse.edges := by simp
      generalize p.reverse = r at hpr hE
      cases r with
      | cons hadj r =>
        rename_i x
        cases x with
        | inr x => exact (show False from hadj).elim
        | inl x =>
          have hx : m.val = x := hadj
          subst x
          have hr : r.IsPath := ((Walk.cons_isPath_iff _ r).mp hpr).1
          obtain ⟨q, hq, hqeq⟩ := coreWalk_exists hr
          refine ⟨q.reverse, hq.reverse, ?_⟩
          intro v w
          have hrmem : s(v,w) ∈ q.reverse.edges ↔ s(v,w) ∈ q.edges := by simp
          apply (hE v w).trans
          apply Iff.trans _ hrmem.symm
          rw [Walk.edges_cons, List.mem_cons, or_iff_right (inl_edge_ne_leaf v w m.val m),
            ← hqeq, Walk.edges_map]
          change Sym2.map Sum.inl s(v,w) ∈ List.map (Sym2.map Sum.inl) q.edges ↔ s(v,w) ∈ q.edges
          exact List.mem_map_of_injective inl_sym2_injective

  have trim_walk {V : Type} [Fintype V] {G : SimpleGraph V} {M : Finset V}
      {a b : V ⊕ ↥M} (p : (withLeaves G M).Walk a b) (hp : p.IsPath) :
      ∃ q : G.Walk (anchor a) (anchor b), q.IsPath ∧ ∀ v w : V,
        (s(Sum.inl v, Sum.inl w) ∈ p.edges ↔ s(v, w) ∈ q.edges) := by
    cases a with
    | inl a => exact trim_from_core p hp
    | inr m =>
      cases p with
      | nil => exact ⟨.nil, Walk.IsPath.nil, by simp⟩
      | cons h p =>
        rename_i u
        cases u with
        | inr u => exact (show False from h).elim
        | inl u =>
          have hm : m.val = u := h
          subst u
          obtain ⟨q, hq, he⟩ := trim_from_core p ((Walk.cons_isPath_iff _ p).mp hp).1
          refine ⟨q, hq, ?_⟩
          intro v w
          rw [Walk.edges_cons, List.mem_cons, or_iff_right (inl_edge_ne_leaf v w m.val m)]
          exact he v w

  have count_cons {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (x : Piece G) (L : List (Piece G)) (v : V) :
      endCount (x :: L) v = (if x.1 = v ∨ x.2.1 = v then 1 else 0) + endCount L v := by
    by_cases h : x.1 = v ∨ x.2.1 = v <;> simp [endCount, h, Nat.add_comm]

  have endCount_le_degree {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (Piece G)} (hL : PathList G L) (v : V) :
      endCount L v ≤ G.degree v := by
    classical
    have hneighbor : G.neighborFinset v =
        Finset.univ.filter (fun w => ∃ x ∈ L, x.2.2.Adj v w) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← SimpleGraph.mem_edgeSet, ← hL.2.2]
      simp [Subgraph.mem_edgeSet]
    rw [← G.card_neighborFinset_eq_degree, hneighbor, card_neighbors_on_paths L v hL.2.1]
    have hpath := hL.1
    clear hneighbor hL
    induction L with
    | nil => simp [endCount]
    | cons x L ih =>
      obtain ⟨hne, p, hp, heq⟩ := hpath x (by simp)
      rw [count_cons, List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ (ih (fun z hz => hpath z (by simp [hz])))
      by_cases hv : x.1 = v ∨ x.2.1 = v
      · rw [if_pos hv, ← heq]
        have hcard : ((Finset.univ : Finset V).filter (p.toSubgraph.Adj v)).card =
            (p.toSubgraph.neighborSet v).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext w
          simp [Subgraph.mem_neighborSet]
        rw [hcard]
        rcases hv with rfl | rfl
        · rw [hp.neighborSet_toSubgraph_startpoint (fun h => hne (Walk.Nil.eq h)), Set.ncard_singleton]
        · rw [hp.neighborSet_toSubgraph_endpoint (fun h => hne (Walk.Nil.eq h)), Set.ncard_singleton]
      · simp [hv]

  let extraEnds {V : Type} [DecidableEq V] {G : SimpleGraph V} {M : Finset V}
      (L : List (Piece (withLeaves G M))) (v : V) : ℕ :=
    if h : v ∈ M then endCount L (.inr ⟨v, h⟩) else 0

  have trim_piece {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {M : Finset V} (x : Piece (withLeaves G M))
      (hx : ∃ p : (withLeaves G M).Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) :
      ∃ P : List (Piece G),
        (∀ z ∈ P, z.1 ≠ z.2.1 ∧ ∃ p : G.Walk z.1 z.2.1, p.IsPath ∧ p.toSubgraph = z.2.2) ∧
        P.Pairwise (fun z w => Disjoint z.2.2.edgeSet w.2.2.edgeSet) ∧
        (∀ v w, (∃ z ∈ P, z.2.2.Adj v w) ↔ x.2.2.Adj (.inl v) (.inl w)) ∧
        (∀ v, endCount P v ≤ endCount [x] (.inl v) + extraEnds [x] v) := by
    obtain ⟨p, hp, hsub⟩ := hx
    rw [← hsub]
    obtain ⟨q, hq, he⟩ := trim_walk p hp
    have hAdj (v w : V) : q.toSubgraph.Adj v w ↔ p.toSubgraph.Adj (.inl v) (.inl w) := by
      rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph]
      exact (he v w).symm
    by_cases hsame : anchor x.1 = anchor x.2.1
    · refine ⟨[], by simp, by simp, ?_, by simp [endCount]⟩
      intro v w
      have hnil : q.Nil := by
        let r := q.copy rfl hsame.symm
        have hr : r.IsPath := Walk.IsPath.mk' ((Walk.support_copy _ _ _).symm ▸ hq.support_nodup)
        have hn := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hr)
        exact Walk.length_eq_zero_iff.mp (by simpa only [r, Walk.length_copy] using hn)
      have hadj : ¬ q.toSubgraph.Adj v w := by
        intro h
        have hedge : s(v,w) ∈ q.edges := (Walk.mem_edges_toSubgraph _).mp (Subgraph.mem_edgeSet.mpr h)
        have hlen := List.length_pos_of_mem hedge
        rw [Walk.length_edges, Walk.length_eq_zero_iff.mpr hnil] at hlen
        omega
      simpa only [List.not_mem_nil, false_and, exists_false, false_iff, ← hAdj] using hadj
    · let z : Piece G := (anchor x.1, anchor x.2.1, q.toSubgraph)
      refine ⟨[z], ?_, by simp, ?_, ?_⟩
      · intro w hw
        have h : w = z := List.mem_singleton.mp hw
        subst w
        exact ⟨hsame, q, hq, rfl⟩
      · intro v w
        simpa [z] using hAdj v w
      · intro v
        by_cases hz : anchor x.1 = v ∨ anchor x.2.1 = v
        · have aux (a : V ⊕ ↥M) (ha : anchor a = v) :
              a = .inl v ∨ ∃ hv : v ∈ M, a = .inr ⟨v, hv⟩ := by
            cases a with
            | inl a => exact Or.inl (congrArg Sum.inl ha)
            | inr a =>
              have h : a.val = v := ha
              subst v
              exact Or.inr ⟨a.property, rfl⟩
          rcases hz with h | h
          · rcases aux _ h with hh | ⟨hv, hh⟩
            · simp [z, anchor, endCount, extraEnds, hh]
            · simp [z, anchor, endCount, extraEnds, hv, hh]
          · rcases aux _ h with hh | ⟨hv, hh⟩
            · simp [z, anchor, endCount, extraEnds, hh]
            · simp [z, anchor, endCount, extraEnds, hv, hh]
        · simp [z, endCount, hz]

  have trim_list {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {M : Finset V} (L : List (Piece (withLeaves G M)))
      (hpaths : ∀ x ∈ L, ∃ p : (withLeaves G M).Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
      (hdisj : L.Pairwise (fun z w => Disjoint z.2.2.edgeSet w.2.2.edgeSet)) :
      ∃ P : List (Piece G),
        (∀ z ∈ P, z.1 ≠ z.2.1 ∧ ∃ p : G.Walk z.1 z.2.1, p.IsPath ∧ p.toSubgraph = z.2.2) ∧
        P.Pairwise (fun z w => Disjoint z.2.2.edgeSet w.2.2.edgeSet) ∧
        (∀ v w, (∃ z ∈ P, z.2.2.Adj v w) ↔ ∃ x ∈ L, x.2.2.Adj (.inl v) (.inl w)) ∧
        (∀ v, endCount P v ≤ endCount L (.inl v) + extraEnds L v) := by
    induction L with
    | nil => exact ⟨[], by simp, by simp, by simp, by simp [endCount]⟩
    | cons x L ih =>
      obtain ⟨hdisx, hdisL⟩ := List.pairwise_cons.mp hdisj
      obtain ⟨P, hP, hPdis, hPed, hPcount⟩ := trim_piece x (hpaths x (by simp))
      obtain ⟨Q, hQ, hQdis, hQed, hQcount⟩ := ih (fun z hz => hpaths z (by simp [hz])) hdisL
      refine ⟨P ++ Q, ?_, ?_, ?_, ?_⟩
      · intro z hz
        exact (List.mem_append.mp hz).elim (hP z) (hQ z)
      · rw [List.pairwise_append]
        refine ⟨hPdis, hQdis, ?_⟩
        intro z hz w hw
        rw [Set.disjoint_left]
        intro e hez hew
        induction e using Sym2.ind with
        | _ v u =>
          have hx' := (hPed v u).mp ⟨z, hz, Subgraph.mem_edgeSet.mp hez⟩
          obtain ⟨a, ha, hed⟩ := (hQed v u).mp ⟨w, hw, Subgraph.mem_edgeSet.mp hew⟩
          exact Set.disjoint_left.mp (hdisx a ha) (Subgraph.mem_edgeSet.mpr hx')
            (Subgraph.mem_edgeSet.mpr hed)
      · intro v w
        simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, hPed, hQed]
      · intro v
        have hp := hPcount v
        have hq := hQcount v
        unfold extraEnds at *
        simp only [endCount, List.countP_append, List.countP_cons, List.countP_nil] at hp hq ⊢
        split_ifs at hp hq ⊢ <;> omega

  have trim_path_list {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {M : Finset V} (L : List (Piece (withLeaves G M))) (hL : PathList (withLeaves G M) L) :
      ∃ P : List (Piece G), PathList G P ∧
        ∀ v, endCount P v ≤ endCount L (.inl v) + extraEnds L v := by
    obtain ⟨P, hP, hdis, hed, hcount⟩ := trim_list L (fun x hx => (hL.1 x hx).2) hL.2.1
    refine ⟨P, ⟨hP, hdis, ?_⟩, hcount⟩
    ext e
    induction e using Sym2.ind with
    | _ v w =>
      change _ ↔ (withLeaves G M).Adj (.inl v) (.inl w)
      rw [← SimpleGraph.mem_edgeSet, ← hL.2.2]
      simpa only [Set.mem_iUnion, Subgraph.mem_edgeSet, exists_prop] using hed v w

  have endCount_at_leaf {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      {M : Finset V} [DecidableRel (withLeaves G M).Adj]
      {L : List (Piece (withLeaves G M))} (hL : PathList (withLeaves G M) L) (m : ↥M) :
      endCount L (.inr m) = 1 := by
    have hb := endCount_le_degree hL (.inr m)
    have hp := degree_mod_two_endCount hL (.inr m)
    rw [degree_leaf] at hb hp
    rw [Nat.ModEq] at hp
    omega

  have weighted_from_leaves {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {M : Finset V} [DecidableRel (withLeaves G M).Adj]
      (y : V) (t : V → ℕ) (hM_even : ∀ v ∈ M, Even (G.degree v))
      (hM : ∀ v, v ≠ y → (v ∈ M ↔ normalizedDemand G t v = 1))
      {L : List (Piece (withLeaves G M))} (hL : PathList (withLeaves G M) L)
      (hTotal : 2 * L.length + (if y ∈ M then 1 else 0) ≤ Fintype.card V + M.card + 1)
      (hOff : 2 * L.length + 1 ≤ Fintype.card V + M.card + endCount L (.inl y)) :
      ∃ P : List (Piece G), PathList G P ∧
        error P y (normalizedDemand G t) + 1 ≤ Fintype.card V ∧
        endCount P y + error P y (normalizedDemand G t) ≤ Fintype.card V + 1 := by
    obtain ⟨P, hP, hcount⟩ := trim_path_list L hL
    have hExtra (v : V) : extraEnds L v = if v ∈ M then 1 else 0 := by
      by_cases hv : v ∈ M
      · simp only [extraEnds, dif_pos hv, if_pos hv]
        exact endCount_at_leaf hL ⟨v, hv⟩
      · simp [extraEnds, hv]
    have herror : error P y (normalizedDemand G t) ≤
        ∑ v ∈ Finset.univ.erase y, endCount L (.inl v) := by
      apply Finset.sum_le_sum
      intro v hv
      have hle := hcount v
      rw [hExtra] at hle
      have hvy := (Finset.mem_erase.mp hv).1
      by_cases hm : v ∈ M
      · have hev := (hM v hvy).mp hm
        have hpar := degree_mod_two_endCount hL (.inl v)
        rw [degree_core G M v, if_pos hm] at hpar
        rw [if_pos hm] at hle
        have hmod := (Nat.even_iff.mp (hM_even v hm))
        rw [Nat.ModEq] at hpar
        rw [hev]
        omega
      · have hzero : normalizedDemand G t v = 0 := by
          have hne := fun h => hm ((hM v hvy).mpr h)
          unfold normalizedDemand at hne ⊢
          split_ifs at hne ⊢ <;> simp_all
        rw [hzero]
        simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast]
        simpa [hm] using hle
    have hsum := sum_endCount (fun z hz => (hL.1 z hz).1)
    have hleaf : ∑ m : ↥M, endCount L (.inr m) = M.card := by
      simp [endCount_at_leaf hL]
    rw [Fintype.sum_sum_type, hleaf,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hsum
    have hy := hcount y
    rw [hExtra] at hy
    refine ⟨P, hP, ?_, ?_⟩ <;> omega

  suffices h : ∃ P : List (Piece G), PathList G P ∧ error P y t + 1 ≤ k ∧
      endCount P y + error P y t ≤ k + 1 by
    obtain ⟨P, hP, hOne, hBoth⟩ := h
    exact ⟨P, hP.1, hP.2.1, hP.2.2, hOne, hBoth⟩
  have evenOrderDecomp : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SimpleGraph V)
      [DecidableRel A.Adj], A.Connected → (∀ v, A.degree v ≤ 5) → Even (Fintype.card V) →
        ∃ L : List (Piece A), PathList A L ∧ 2 * L.length ≤ Fintype.card V := by
    intro V _ _ A _ hConn hDeg hEven
    obtain ⟨L, hPaths, hDisjoint, hCover, hLen⟩ := ordinary V A hConn hDeg hEven
    exact ⟨L, ⟨hPaths, hDisjoint, hCover⟩, hLen⟩
  have rootedDecomp : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : SimpleGraph V)
      [DecidableRel A.Adj], A.Connected → (∀ v, A.degree v ≤ 5) →
        ∀ z : V, A.degree z % 2 = Fintype.card V % 2 →
          ∃ L : List (Piece A), PathList A L ∧ 2 * L.length ≤ Fintype.card V + 1 ∧
            2 * L.length + 1 ≤ Fintype.card V + endCount L z := by
    intro V _ _ A _ hConn hDeg z hParity
    obtain ⟨L, hPaths, hDisjoint, hCover, hLen, hRoot⟩ := rooted V A hConn hDeg z hParity
    exact ⟨L, ⟨hPaths, hDisjoint, hCover⟩, hLen, hRoot⟩

  have hpositive : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin k) (by simpa using (show 1 < k by omega)) v
    obtain ⟨p⟩ := hConnected v w
    exact ⟨p.snd, p.adj_snd (fun h => hw (Walk.Nil.eq h).symm)⟩
  suffices ∃ P : List (Piece G), PathList G P ∧ error P y (normalizedDemand G t) + 1 ≤ k ∧
      endCount P y + error P y (normalizedDemand G t) ≤ k + 1 by
    obtain ⟨P, hP, hOne, hBoth⟩ := this
    obtain ⟨Q, hQ, he, herror⟩ := lift_normalized_demand hpositive y t ht P hP
    refine ⟨Q, hQ, ?_, ?_⟩ <;> omega
  let M := (Finset.univ.erase y).filter fun v => normalizedDemand G t v = 1
  have hy : y ∉ M := by simp [M]
  have hMeven : ∀ v ∈ M, Even (G.degree v) := by
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    by_contra hd
    simp [normalizedDemand, hd] at he
  have hMatches : ∀ v, v ≠ y → (v ∈ M ↔ normalizedDemand G t v = 1) := by
    intro v hv
    simp [M, hv]
  have hdegree (K : Finset (Fin k)) (hK : ∀ v ∈ K, Even (G.degree v))
      (w : Fin k ⊕ ↥K) : (withLeaves G K).degree w ≤ 5 := by
    cases w with
    | inl v =>
      have hv := hMax v
      rw [degree_core]
      by_cases hm : v ∈ K
      · rw [if_pos hm]
        have he := Nat.even_iff.mp (hK v hm)
        omega
      · simpa [hm] using hv
    | inr m => simp [degree_leaf]
  have hEvenAugment (K : Finset (Fin k)) (hK : ∀ v ∈ K, Even (G.degree v))
      (hMatch : ∀ v, v ≠ y → (v ∈ K ↔ normalizedDemand G t v = 1))
      (hEven : Even (k + K.card))
      (hOdd : Odd ((withLeaves G K).degree (.inl y))) :
      ∃ P : List (Piece G), PathList G P ∧ error P y (normalizedDemand G t) + 1 ≤ k ∧
        endCount P y + error P y (normalizedDemand G t) ≤ k + 1 := by
    have hEven' : Even (Fintype.card (Fin k ⊕ ↥K)) := by
      simpa [Fintype.card_sum] using hEven
    obtain ⟨L, hL, hb⟩ := evenOrderDecomp _ (withLeaves G K) (withLeaves_connected K hConnected)
      (hdegree K hK) hEven'
    have hs : 2 * L.length ≤ k + K.card := by simpa [Fintype.card_sum] using hb
    have hr := degree_mod_two_endCount hL (.inl y)
    have hPos : 1 ≤ endCount L (.inl y) := by
      rw [Nat.ModEq] at hr
      have ho := Nat.odd_iff.mp hOdd
      omega
    have hTotal : 2 * L.length + (if y ∈ K then 1 else 0) ≤ Fintype.card (Fin k) + K.card + 1 := by
      rw [Fintype.card_fin]
      split_ifs <;> omega
    have hOff : 2 * L.length + 1 ≤ Fintype.card (Fin k) + K.card + endCount L (.inl y) := by
      rw [Fintype.card_fin]
      omega
    simpa only [Fintype.card_fin] using weighted_from_leaves y t hK hMatch hL hTotal hOff
  have hyDeg : (withLeaves G M).degree (.inl y) = G.degree y := by simp [degree_core, hy]
  by_cases hParity : G.degree y % 2 = (k + M.card) % 2
  · have hp : (withLeaves G M).degree (.inl y) % 2 = Fintype.card (Fin k ⊕ ↥M) % 2 := by
      simpa [hyDeg, Fintype.card_sum] using hParity
    obtain ⟨L, hL, hLen, hRoot⟩ := rootedDecomp _ (withLeaves G M) (withLeaves_connected M hConnected)
      (hdegree M hMeven) (.inl y) hp
    have hTotal : 2 * L.length + (if y ∈ M then 1 else 0) ≤ Fintype.card (Fin k) + M.card + 1 := by
      simpa [hy, Fintype.card_sum] using hLen
    have hOff : 2 * L.length + 1 ≤ Fintype.card (Fin k) + M.card + endCount L (.inl y) := by
      simpa [Fintype.card_sum] using hRoot
    simpa only [Fintype.card_fin] using weighted_from_leaves y t hMeven hMatches hL hTotal hOff
  · by_cases hEven : Even (k + M.card)
    · apply hEvenAugment M hMeven hMatches hEven
      rw [hyDeg, Nat.odd_iff]
      have he := Nat.even_iff.mp hEven
      omega
    · let K := insert y M
      have hyK : y ∈ K := by simp [K]
      have he : (k + M.card) % 2 ≠ 0 := fun h => hEven (Nat.even_iff.mpr h)
      have hyEven : Even (G.degree y) := Nat.even_iff.mpr (by omega)
      have hK (v : Fin k) (hv : v ∈ K) : Even (G.degree v) := by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hyEven
        · exact hMeven v hv
      have hMatch (v : Fin k) (hv : v ≠ y) : v ∈ K ↔ normalizedDemand G t v = 1 := by
        simpa [K, hv] using hMatches v hv
      have hN : Even (k + K.card) := by
        rw [show K.card = M.card + 1 from Finset.card_insert_of_notMem hy, Nat.even_iff]
        omega
      apply hEvenAugment K hK hMatch hN
      rw [degree_core, if_pos hyK, Nat.odd_iff]
      have hyZero := Nat.even_iff.mp hyEven
      omega

end OMA.R_Erdos583_erdos_583_R2_H1_R1
