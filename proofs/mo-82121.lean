import OMAStatements.S_mo_82121

namespace OMA.S_mo_82121

private lemma reachable_of_common_endpoint {V : Type*} {G : SimpleGraph V}
    {e f : G.edgeSet} {v : V} (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) :
    G.lineGraph.Reachable e f := by
  by_cases h : e = f
  · subst f
    exact SimpleGraph.Reachable.rfl
  · exact (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, he, hf⟩).reachable

private lemma lineGraph_reachable_along_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (walk : G.Walk u v) :
    ∀ (e f : G.edgeSet), u ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) →
      G.lineGraph.Reachable e f := by
  induction walk with
  | nil =>
    intro e f he hf
    exact reachable_of_common_endpoint he hf
  | @cons a b _ hab _ ih =>
    intro e f he hf
    let middle : G.edgeSet := ⟨s(a, b), hab⟩
    exact (reachable_of_common_endpoint (f := middle) he (Sym2.mem_mk_left a b)).trans
      (ih middle f (Sym2.mem_mk_right a b) hf)

private lemma connected_lineGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hasEdge : Nonempty G.edgeSet) : G.lineGraph.Connected := by
  refine { preconnected := ?_, nonempty := hasEdge }
  have endpoint (e : G.edgeSet) : ∃ v : V, v ∈ (e : Sym2 V) :=
    Sym2.inductionOn (e : Sym2 V) fun a b => ⟨a, Sym2.mem_mk_left a b⟩
  intro e f
  obtain ⟨u, hu⟩ := endpoint e
  obtain ⟨v, hv⟩ := endpoint f
  obtain ⟨walk⟩ := hG u v
  exact lineGraph_reachable_along_walk walk e f hu hv

private lemma hasRegularVine_of_card (k : ℕ) {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Nat.card V = k + 1) :
    HasRegularVine k T := by
  induction k generalizing V with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => exact hT
    | succ k =>
      have count := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
      have edges : Nat.card T.edgeSet = k + 1 + 1 := by
        rw [hcard] at count
        exact Nat.add_right_cancel count
      have hasEdge : Nonempty T.edgeSet :=
        (Nat.card_pos_iff.mp (edges.symm ▸ Nat.zero_lt_succ (k + 1))).1
      obtain ⟨U, hUle, hU⟩ := (connected_lineGraph hT.connected hasEdge).exists_isTree_le
      exact And.intro hT ⟨U, hUle, ih hU edges⟩

end OMA.S_mo_82121

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T hT
  cases n with
  | zero => trivial
  | succ k =>
    exact OMA.S_mo_82121.hasRegularVine_of_card k hT (Nat.card_fin (k + 1))
