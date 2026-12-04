import OMAStatements.S_mo_79198
import Mathlib

/-!
Every edge of G has tree distance at least 1 in a spanning tree T, and every non-tree edge
closes a cycle with the tree path between its ends, so its tree distance is at least girth - 1.
A spanning tree has n - 1 edges, which gives the bound for every T, hence for the infimum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  have key : ∀ (inst : Fintype G.edgeSet) (T : SimpleGraph V), T ≤ G → T.IsTree →
      (Fintype.card V - 1) + (G.girth - 1) * (Nat.card G.edgeSet - (Fintype.card V - 1)) ≤
        ∑ e ∈ G.edgeFinset, OMA.S_mo_79198.edgeDistance T e := by
    intro inst T hTG hT
    have h1 : ∀ e, e ∈ G.edgeSet → 1 ≤ OMA.S_mo_79198.edgeDistance T e := by
      refine Sym2.ind ?_
      intro u v h
      have hne : u ≠ v := (show G.Adj u v from h).ne
      have : T.dist u v ≠ 0 := fun h0 => hne ((hT.connected.dist_eq_zero_iff).mp h0)
      show 1 ≤ T.dist u v
      omega
    have h2 : ∀ e, e ∈ G.edgeSet → e ∉ T.edgeSet →
        G.girth - 1 ≤ OMA.S_mo_79198.edgeDistance T e := by
      refine Sym2.ind ?_
      intro u v h hn
      have hGa : G.Adj u v := h
      have hTn : ¬ T.Adj u v := fun h' => hn h'
      obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist u v
      have hcyc : (SimpleGraph.Walk.cons hGa.symm (p.mapLe hTG)).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨hp.mapLe hTG, ?_⟩
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
        intro hm
        exact hTn (show T.Adj v u from p.edges_subset_edgeSet hm).symm
      have hg := SimpleGraph.girth_le_length hcyc
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe, hpl] at hg
      show G.girth - 1 ≤ T.dist u v
      omega
    have : Fintype T.edgeSet := Fintype.ofFinite _
    have hTc := hT.card_edgeFinset
    have hfilt : G.edgeFinset.filter (fun e => e ∈ T.edgeSet) = T.edgeFinset := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.edgeSet_subset_edgeSet.mpr hTG h, h⟩⟩
    have hm : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    have hcard := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
      (fun e => e ∈ T.edgeSet)
    rw [hfilt] at hcard
    rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e => e ∈ T.edgeSet), hfilt]
    have s1 := Finset.card_nsmul_le_sum T.edgeFinset (OMA.S_mo_79198.edgeDistance T) 1
      (fun e he => h1 e (SimpleGraph.edgeSet_subset_edgeSet.mpr hTG
        (SimpleGraph.mem_edgeFinset.mp he)))
    have s2 := Finset.card_nsmul_le_sum (G.edgeFinset.filter (fun e => ¬ e ∈ T.edgeSet))
      (OMA.S_mo_79198.edgeDistance T) (G.girth - 1)
      (fun e he => by
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        exact h2 e he.1 he.2)
    rw [smul_eq_mul, mul_one] at s1
    rw [smul_eq_mul, mul_comm] at s2
    have hb : Nat.card G.edgeSet - (Fintype.card V - 1) =
        (G.edgeFinset.filter (fun e => ¬ e ∈ T.edgeSet)).card := by
      omega
    have ha : Fintype.card V - 1 = T.edgeFinset.card := by
      omega
    rw [hb, ha]
    exact Nat.add_le_add s1 s2
  obtain ⟨T0, hT0G, hT0⟩ := hG.exists_isTree_le
  dsimp only [OMA.S_mo_79198.minStretch]
  apply le_csInf
  · exact ⟨_, T0, hT0G, hT0, rfl⟩
  · rintro s ⟨T, hTG, hT, rfl⟩
    exact key _ T hTG hT
