import OMAStatements.S_mo_155630


open SimpleGraph Finset

lemma cycleGraph_isCycles (n : ℕ) : (cycleGraph (n+3)).IsCycles := by
  intro v hv
  rw [Set.ncard_eq_toFinset_card']
  change ((cycleGraph (n+3)).neighborFinset v).card = 2
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact SimpleGraph.cycleGraph_degree_three_le

lemma mem_support_of_reachable_of_isCycle_of_isCycles
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hcyc : G.IsCycles)
    {a x y : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hx : x ∈ p.support) (hxy : G.Reachable x y) : y ∈ p.support := by
  rw [G.reachable_eq_reflTransGen] at hxy
  induction hxy with
  | refl => exact hx
  | @tail b c _ hyz ih =>
      have hbverts : b ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr ih
      have hsub : p.toSubgraph.Adj b c :=
        (hp.adj_toSubgraph_iff_of_isCycles hcyc hbverts c).mpr hyz
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub.symm)

lemma mem_support_of_isCycle_of_isCycles_of_preconnected
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Preconnected) (hcyc : G.IsCycles)
    {a y : V} {p : G.Walk a a} (hp : p.IsCycle) :
    y ∈ p.support := by
  exact mem_support_of_reachable_of_isCycle_of_isCycles hcyc hp p.start_mem_support (hconn a y)

lemma edge_mem_edges_of_isCycle_of_isCycles_of_preconnected
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Preconnected) (hcyc : G.IsCycles)
    {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : e ∈ p.edges := by
  cases e with
  | h x y =>
      have hxmem : x ∈ p.support :=
        mem_support_of_isCycle_of_isCycles_of_preconnected hconn hcyc hp
      have hxverts : x ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr hxmem
      have hsub : p.toSubgraph.Adj x y :=
        (hp.adj_toSubgraph_iff_of_isCycles hcyc hxverts y).mpr (G.mem_edgeSet.mp he)
      exact (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub)

lemma cycleGraph_edge_mem_edges_of_isCycle
    {n : ℕ} {a : Fin (n+3)} {p : (cycleGraph (n+3)).Walk a a}
    (hp : p.IsCycle) {e : Sym2 (Fin (n+3))}
    (he : e ∈ (cycleGraph (n+3)).edgeSet) : e ∈ p.edges := by
  exact edge_mem_edges_of_isCycle_of_isCycles_of_preconnected
    (cycleGraph_connected.preconnected) (cycleGraph_isCycles n) hp he

lemma getLast_notMem_dropLast_of_nodup {α : Type*} [DecidableEq α]
    {l : List α} (hnodup : l.Nodup) (hl : l ≠ []) :
    l.getLast hl ∉ l.dropLast := by
  intro hmem
  have hcount : l.count (l.getLast hl) = 1 :=
    List.count_eq_one_of_mem hnodup (List.getLast_mem hl)
  have hpos : 0 < l.dropLast.count (l.getLast hl) := List.count_pos_iff.mpr hmem
  have hdecomp : l.dropLast ++ [l.getLast hl] = l := List.dropLast_append_getLast hl
  have hcountcat : List.count (l.getLast hl) (l.dropLast ++ [l.getLast hl]) = 1 := by
    rw [hdecomp]
    exact hcount
  rw [List.count_append, List.count_singleton_self] at hcountcat
  omega

lemma mem_tail_dropLast_support_of_isCycle
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (x : V) :
    x ∈ c.tail.dropLast.support ↔ x ∈ c.support ∧ x ≠ v := by
  have hnotnil : ¬ c.Nil := hc.not_nil
  have hctailnotnil : ¬ c.tail.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length, SimpleGraph.Walk.length_tail]
    have hlen := hc.three_le_length
    omega
  rw [SimpleGraph.Walk.support_dropLast hctailnotnil]
  have hnodupTail : c.tail.support.Nodup := hc.isPath_tail.support_nodup
  have hl : c.tail.support ≠ [] := by simp
  have hlast : c.tail.support.getLast hl = v := (c.tail).getLast_support
  constructor
  · intro hx
    have hxTail : x ∈ c.tail.support := List.mem_of_mem_dropLast hx
    have hxTailC : x ∈ c.support.tail := by
      simpa [SimpleGraph.Walk.support_tail_of_not_nil c hnotnil] using hxTail
    have hxsupp : x ∈ c.support := by
      rw [c.mem_support_iff]
      exact Or.inr hxTailC
    refine ⟨hxsupp, ?_⟩
    intro hxv
    subst x
    have hx2 : c.tail.support.getLast hl ∈ c.tail.support.dropLast := by
      simpa [hlast] using hx
    exact getLast_notMem_dropLast_of_nodup hnodupTail hl hx2
  · rintro ⟨hxsupp, hne⟩
    have hxor := (c.mem_support_iff).mp hxsupp
    have hxTailC : x ∈ c.support.tail := hxor.resolve_left hne
    have hxTail : x ∈ c.tail.support := by
      simpa [SimpleGraph.Walk.support_tail_of_not_nil c hnotnil] using hxTailC
    exact List.mem_dropLast_of_mem_of_ne_getLast hxTail (by simpa [hlast] using hne)

lemma cycleGraph_induce_compl_singleton_connected (n : ℕ) (v : Fin (n+3)) :
    ((cycleGraph (n+3)).induce ({v}ᶜ : Set (Fin (n+3)))).Connected := by
  let c0 := cycleGraph.cycle n
  have hc0 : c0.IsCycle := cycleGraph.isCycle_cycle
  have hv0 : v ∈ c0.support := by
    exact mem_support_of_isCycle_of_isCycles_of_preconnected
      (cycleGraph_connected.preconnected) (cycleGraph_isCycles n) hc0
  let c := c0.rotate v hv0
  have hc : c.IsCycle := by
    dsimp [c]
    exact (SimpleGraph.Walk.isCycle_rotate hv0).mpr hc0
  have hspan : ∀ x : Fin (n+3), x ∈ c.support := by
    intro x
    rw [SimpleGraph.Walk.mem_support_rotate_iff]
    exact mem_support_of_isCycle_of_isCycles_of_preconnected
      (cycleGraph_connected.preconnected) (cycleGraph_isCycles n) hc0
  have hset : {x | x ∈ c.tail.dropLast.support} = ({v}ᶜ : Set (Fin (n+3))) := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [mem_tail_dropLast_support_of_isCycle hc x]
    constructor
    · rintro ⟨-, hne⟩
      exact hne
    · intro hx
      exact ⟨hspan x, hx⟩
  rw [← hset]
  exact SimpleGraph.Walk.connected_induce_support c.tail.dropLast

lemma cycleGraph_edgeFinset_card (n : ℕ) :
    (cycleGraph (n+3)).edgeFinset.card = n+3 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph (n+3))
  have h2 : 2 * (n+3) = 2 * (cycleGraph (n+3)).edgeFinset.card := by
    calc 2 * (n+3) = ∑ v : Fin (n+3), (cycleGraph (n+3)).degree v := by
          simp [SimpleGraph.cycleGraph_degree_three_le, Finset.card_univ, mul_comm]
      _ = 2 * (cycleGraph (n+3)).edgeFinset.card := hsum
  omega

lemma cycleGraph_edge_eq_or_mem_of_reachable
    {n : ℕ} {S : Finset (Sym2 (Fin (n+3)))}
    (hSE : S ⊆ (cycleGraph (n+3)).edgeFinset)
    {a b : Fin (n+3)}
    (hfE : s(a, b) ∈ (cycleGraph (n+3)).edgeFinset)
    (hfnotS : s(a, b) ∉ S)
    (hreach : (fromEdgeSet (S : Set (Sym2 (Fin (n+3))))).Reachable a b) :
    ∀ x ∈ (cycleGraph (n+3)).edgeFinset, x = s(a, b) ∨ x ∈ S := by
  let G := cycleGraph (n+3)
  have hfEdge : s(a, b) ∈ G.edgeSet := G.mem_edgeFinset.mp hfE
  have hadj : G.Adj a b := G.mem_edgeSet.mp hfEdge
  obtain ⟨pH, hpH⟩ := hreach.exists_isPath
  have hpHedgeS : ∀ f ∈ pH.edges, f ∈ S := by
    intro f hf
    have hfH : f ∈ (fromEdgeSet (S : Set (Sym2 (Fin (n+3))))).edgeSet :=
      pH.edges_subset_edgeSet hf
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hfH
    exact hfH.1
  have hpHedgeG : ∀ f ∈ pH.edges, f ∈ G.edgeSet := by
    intro f hf
    have hfS : f ∈ S := hpHedgeS f hf
    exact G.mem_edgeFinset.mp (hSE hfS)
  let q : G.Walk a b := pH.transfer G hpHedgeG
  have hqpath : q.IsPath := hpH.transfer hpHedgeG
  have hqedgesS : ∀ f ∈ q.edges, f ∈ S := by
    intro f hf
    have hf' : f ∈ pH.edges := by
      simpa [q, SimpleGraph.Walk.edges_transfer] using hf
    exact hpHedgeS f hf'
  have hqbad : s(a, b) ∉ q.edges := fun hf => hfnotS (hqedgesS _ hf)
  let c : G.Walk a a := SimpleGraph.Walk.cons hadj q.reverse
  have hc : c.IsCycle := by
    dsimp [c]
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · exact hqpath.reverse
    · simpa using hqbad
  intro x hxE
  have hxEdge : x ∈ G.edgeSet := G.mem_edgeFinset.mp hxE
  have hxc : x ∈ c.edges := cycleGraph_edge_mem_edges_of_isCycle hc hxEdge
  have hxlist : x ∈ s(a, b) :: q.reverse.edges := by
    simpa [c] using hxc
  rw [List.mem_cons] at hxlist
  rcases hxlist with rfl | hxrev
  · exact Or.inl rfl
  · right
    have hxq : x ∈ q.edges := by
      simpa using hxrev
    exact hqedgesS x hxq

lemma deleteEdges_eq_fromEdgeSet_edgeFinset {n : ℕ} (e : Sym2 (Fin (n+3))) :
    (cycleGraph (n+3)).deleteEdges {e} =
      fromEdgeSet (((cycleGraph (n+3)).edgeFinset \ {e} : Finset _) : Set _) := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · intro h
    constructor
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rw [SimpleGraph.mem_edgeFinset]
        exact h.1
      · simpa using h.2
    · exact h.1.ne
  · intro h
    constructor
    · have hxE : s(x, y) ∈ (cycleGraph (n+3)).edgeFinset :=
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp h.1)).1
      exact (cycleGraph (n+3)).mem_edgeFinset.mp hxE
    · have hxne : s(x, y) ∉ ({e} : Finset _) :=
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp h.1)).2
      simpa using hxne

lemma cycleGraph_good_eq_sdiff_of_card_one
    (n : ℕ) (B : Finset (Sym2 (Fin (n+3))))
    (hBE : B ⊆ (cycleGraph (n+3)).edgeFinset) (hcard : B.card = 1) :
    OMA.S_mo_155630.good (cycleGraph (n+3)).edgeFinset B =
      {(cycleGraph (n+3)).edgeFinset \ B} := by
  classical
  let G := cycleGraph (n+3)
  let E := G.edgeFinset
  obtain ⟨e, hB⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨u, v⟩ := e
  ext S
  constructor
  · intro hS
    rw [Finset.mem_singleton]
    simp only [OMA.S_mo_155630.good, Finset.mem_filter, Finset.mem_powerset] at hS
    rcases hS with ⟨hSpow, hdis, a, b, habB, hreach⟩
    have hSE' : S ⊆ E := hSpow
    have hfE' : s(a, b) ∈ E := hBE habB
    have hfnotS : s(a, b) ∉ S := (Finset.disjoint_left.mp hdis) habB
    have hAll := cycleGraph_edge_eq_or_mem_of_reachable hSE' hfE' hfnotS hreach
    have hdiff_subset : E \ B ⊆ S := by
      intro x hx
      have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
      have hxnotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      rcases hAll x hxE with hxeq | hxS
      · subst x
        exact (hxnotB habB).elim
      · exact hxS
    have hS_subset_diff : S ⊆ E \ B := by
      intro x hxS
      rw [Finset.mem_sdiff]
      constructor
      · exact hSE' hxS
      · intro hxB
        exact (Finset.disjoint_left.mp hdis) hxB hxS
    exact subset_antisymm hS_subset_diff hdiff_subset
  · intro hS
    rw [Finset.mem_singleton] at hS
    subst S
    simp only [OMA.S_mo_155630.good, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact Finset.sdiff_subset
    constructor
    · exact disjoint_sdiff_self_left.symm
    · have heBmem : s(u, v) ∈ B := by simp [hB]
      have heE : s(u, v) ∈ E := hBE heBmem
      have heEdge : s(u, v) ∈ G.edgeSet := G.mem_edgeFinset.mp heE
      have hcanonmem : s(u, v) ∈ (cycleGraph.cycle n).edges :=
        cycleGraph_edge_mem_edges_of_isCycle cycleGraph.isCycle_cycle heEdge
      have hright : ∃ z, ∃ p : G.Walk z z, p.IsCycle ∧ s(u, v) ∈ p.edges :=
        ⟨0, cycleGraph.cycle n, cycleGraph.isCycle_cycle, hcanonmem⟩
      have hdel : (G.deleteEdges {s(u, v)}).Reachable u v :=
        (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mpr hright).2
      have hgraph0 := deleteEdges_eq_fromEdgeSet_edgeFinset (n := n) (e := s(u, v))
      have hgraph : G.deleteEdges {s(u, v)} = fromEdgeSet ((E \ B : Finset _) : Set _) := by
        dsimp [G, E]
        rw [hB]
        exact hgraph0
      have hreach : (fromEdgeSet ((E \ B : Finset _) : Set _)).Reachable u v := by
        rwa [hgraph] at hdel
      exact ⟨u, v, heBmem, hreach⟩

lemma cycleGraph_good_eq_empty_of_card_ne_one
    (n : ℕ) (B : Finset (Sym2 (Fin (n+3))))
    (hBE : B ⊆ (cycleGraph (n+3)).edgeFinset) (hcard : B.card ≠ 1) :
    OMA.S_mo_155630.good (cycleGraph (n+3)).edgeFinset B = ∅ := by
  classical
  let G := cycleGraph (n+3)
  let E := G.edgeFinset
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  simp only [OMA.S_mo_155630.good, Finset.mem_filter, Finset.mem_powerset] at hS
  rcases hS with ⟨hSpow, hdis, a, b, habB, hreach⟩
  have hSE' : S ⊆ E := hSpow
  have hBnonempty : B.Nonempty := ⟨s(a, b), habB⟩
  have hpos : 0 < B.card := Finset.card_pos.mpr hBnonempty
  have hgt : 1 < B.card := by omega
  obtain ⟨x, y, hxB, hyB, hxy⟩ := Finset.one_lt_card_iff.mp hgt
  have hfE' : s(a, b) ∈ E := hBE habB
  have hfnotS : s(a, b) ∉ S := (Finset.disjoint_left.mp hdis) habB
  have hAll := cycleGraph_edge_eq_or_mem_of_reachable hSE' hfE' hfnotS hreach
  by_cases hxeq : x = s(a, b)
  · have hyne : y ≠ s(a, b) := by
      intro hyf
      exact hxy (hxeq.trans hyf.symm)
    have hyE : y ∈ E := hBE hyB
    rcases hAll y hyE with hyeq | hyS
    · exact hyne hyeq
    · exact (Finset.disjoint_left.mp hdis) hyB hyS
  · have hxE : x ∈ E := hBE hxB
    rcases hAll x hxE with hxeq' | hxS
    · exact hxeq hxeq'
    · exact (Finset.disjoint_left.mp hdis) hxB hxS


lemma cycleGraph_probability (n : ℕ) (B : Finset (Sym2 (Fin (n+3))))
    (hBE : B ⊆ (cycleGraph (n+3)).edgeFinset) :
    OMA.S_mo_155630.probability (cycleGraph (n+3)).edgeFinset B =
      if B.card = 1 then 1 / (2 : ℝ)^(n+3) else 0 := by
  by_cases hcard : B.card = 1
  · rw [if_pos hcard]
    rw [OMA.S_mo_155630.probability,
      cycleGraph_good_eq_sdiff_of_card_one n B hBE hcard,
      cycleGraph_edgeFinset_card]
    simp
  · rw [if_neg hcard]
    rw [OMA.S_mo_155630.probability,
      cycleGraph_good_eq_empty_of_card_ne_one n B hBE hcard]
    simp

lemma lower_bound
    (V : Type) (E B W : Finset (Sym2 V)) (hBE : B ⊆ E) (hWE : W ⊆ E)
    (hBW : Disjoint B W)
    (hex : ∃ u v : V, s(u,v) ∈ B ∧
      (fromEdgeSet (W : Set (Sym2 V))).Reachable u v) :
    1 / (2 : ℝ)^(B.card+W.card) ≤ OMA.S_mo_155630.probability E B := by
  classical
  let D := E \ (B ∪ W)
  have hDcard : D.card = E.card - (B.card + W.card) := by
    have hUsub : B ∪ W ⊆ E := Finset.union_subset hBE hWE
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hUsub, Finset.card_union_of_disjoint hBW]
  have hinj : Set.InjOn (fun X => X ∪ W) ↑(D.powerset) := by
    intro X hX Y hY hEq
    have hXD : X ⊆ D := Finset.mem_powerset.mp hX
    have hYD : Y ⊆ D := Finset.mem_powerset.mp hY
    have hXU : Disjoint X (B ∪ W) :=
      Finset.disjoint_of_subset_left hXD disjoint_sdiff_self_left
    have hYU : Disjoint Y (B ∪ W) :=
      Finset.disjoint_of_subset_left hYD disjoint_sdiff_self_left
    have hXW : Disjoint X W :=
      Finset.disjoint_of_subset_right Finset.subset_union_right hXU
    have hYW : Disjoint Y W :=
      Finset.disjoint_of_subset_right Finset.subset_union_right hYU
    exact (Finset.union_sdiff_cancel_right hXW).symm.trans
      ((congrArg (· \ W) hEq).trans (Finset.union_sdiff_cancel_right hYW))
  have hFsub : D.powerset.image (fun X => X ∪ W) ⊆ OMA.S_mo_155630.good E B := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨X, hX, rfl⟩ := hS
    have hXD : X ⊆ D := Finset.mem_powerset.mp hX
    have hXE : X ⊆ E := hXD.trans Finset.sdiff_subset
    have hXU : Disjoint X (B ∪ W) :=
      Finset.disjoint_of_subset_left hXD disjoint_sdiff_self_left
    have hXB : Disjoint X B :=
      Finset.disjoint_of_subset_right Finset.subset_union_left hXU
    simp only [OMA.S_mo_155630.good, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact Finset.union_subset hXE hWE
    constructor
    · rw [Finset.disjoint_union_right]
      exact ⟨hXB.symm, hBW⟩
    · obtain ⟨u, v, huvB, hreachW⟩ := hex
      refine ⟨u, v, huvB, ?_⟩
      have hWsub : (W : Set (Sym2 V)) ⊆ ((X ∪ W : Finset (Sym2 V)) : Set (Sym2 V)) := by
        intro e he
        exact Finset.mem_union_right X he
      exact hreachW.mono (SimpleGraph.fromEdgeSet_mono hWsub)
  have hcardF : (D.powerset.image (fun X => X ∪ W)).card =
      2 ^ (E.card - (B.card + W.card)) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hDcard]
  have hleNat : 2 ^ (E.card - (B.card + W.card)) ≤ (OMA.S_mo_155630.good E B).card := by
    rw [← hcardF]
    exact Finset.card_le_card hFsub
  have hmle : B.card + W.card ≤ E.card := by
    rw [← Finset.card_union_of_disjoint hBW]
    exact Finset.card_le_card (Finset.union_subset hBE hWE)
  have hleReal : (2 : ℝ) ^ (E.card - (B.card + W.card)) ≤ (OMA.S_mo_155630.good E B).card := by
    exact_mod_cast hleNat
  have hpow : (2 : ℝ)^E.card =
      (2 : ℝ)^(B.card+W.card) * (2 : ℝ)^(E.card-(B.card+W.card)) := by
    rw [← pow_add]
    congr
    omega
  have hRne : (2 : ℝ)^(E.card-(B.card+W.card)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hcancel : (2 : ℝ)^(E.card-(B.card+W.card)) /
      ((2 : ℝ)^(B.card+W.card) * (2 : ℝ)^(E.card-(B.card+W.card))) =
      1 / (2 : ℝ)^(B.card+W.card) := by
    rw [div_mul_cancel_right₀ hRne, one_div]
  have hEpos : 0 < (2 : ℝ)^E.card := pow_pos (by norm_num) _
  calc
    1 / (2 : ℝ)^(B.card+W.card)
        = (2 : ℝ)^(E.card-(B.card+W.card)) /
          ((2 : ℝ)^(B.card+W.card) * (2 : ℝ)^(E.card-(B.card+W.card))) :=
          hcancel.symm
    _ = (2 : ℝ)^(E.card-(B.card+W.card)) / (2 : ℝ)^E.card := by
          rw [← hpow]
    _ ≤ (OMA.S_mo_155630.good E B).card / (2 : ℝ)^E.card :=
          div_le_div_of_nonneg_right hleReal hEpos.le
    _ = OMA.S_mo_155630.probability E B := by
          rw [OMA.S_mo_155630.probability]

theorem OMA.solution : type_of% @OMA.S_mo_155630.main := by
  constructor
  · intro n
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact SimpleGraph.cycleGraph_connected
    · intro v
      exact cycleGraph_induce_compl_singleton_connected n v
    · intro B hBE
      exact cycleGraph_probability n B hBE
  · intro V E B W hBE hWE hBW hex
    exact lower_bound V E B W hBE hWE hBW hex
