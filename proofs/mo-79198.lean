import OMAStatements.S_mo_79198

namespace OMA.X_mo_79198
open SimpleGraph OMA.S_mo_79198

lemma nontree_bound {V : Type} (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hG : G.Adj u v) (hn : ¬ T.Adj u v) : G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp, hl⟩ := hT.connected.exists_path_of_dist v u
  have hc : (Walk.cons hG (p.mapLe hTG)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp.mapLe hTG, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro he
    exact hn (p.edges_subset_edgeSet he)
  have := G.girth_le_length hc
  rw [Walk.length_cons, Walk.length_mapLe, hl, dist_comm] at this
  omega

lemma tree_bound {V : Type} (T : SimpleGraph V) {u v : V} (h : T.Adj u v) :
    T.dist u v = 1 := dist_eq_one_iff_adj.mpr h

lemma stretch_bound {V : Type} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G)
    (hT : T.IsTree) [Fintype G.edgeSet] :
    (Fintype.card V - 1) +
      (G.girth - 1) * (Nat.card G.edgeSet - (Fintype.card V - 1)) ≤
      ∑ e ∈ G.edgeFinset, edgeDistance T e := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hTG he
  have hcard := hT.card_edgeFinset
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ e ∈ T.edgeFinset, edgeDistance T e = T.edgeFinset.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h a b => exact tree_bound T he
  have h2 : (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
      ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h a b => exact nontree_bound G T hTG hT he.1 he.2
  rw [Finset.card_sdiff_of_subset hsub] at h2
  rw [h1]
  have : T.edgeFinset.card = Fintype.card V - 1 := by omega
  rw [this] at h2 ⊢
  omega

end OMA.X_mo_79198

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  unfold OMA.S_mo_79198.minStretch
  apply le_csInf
  · exact ⟨_, T, hTG, hT, rfl⟩
  · rintro s ⟨T', hT'G, hT', rfl⟩
    exact @OMA.X_mo_79198.stretch_bound V _ G T' hT'G hT' (Fintype.ofFinite _)
