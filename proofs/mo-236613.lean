import OMAStatements.S_mo_236613

open SimpleGraph OMA.S_mo_236613

private theorem singletonDepth {V : Type} (G : SimpleGraph V) (v : V) (h : ℕ) :
    (G.singletonSubgraph v).coe.IsTree ∧ ∃ r : (G.singletonSubgraph v).verts,
      ∀ w : (G.singletonSubgraph v).verts, (G.singletonSubgraph v).coe.edist r w ≤ h := by
  refine ⟨IsTree.coe_singletonSubgraph G v, ⟨v, by simp⟩, fun w => ?_⟩
  rw [Subsingleton.elim w (⟨v, by simp⟩ : (G.singletonSubgraph v).verts), edist_self]
  exact zero_le

theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro V G vs es hv he
  have hvmem (v : V) : G.singletonSubgraph v ∈ edgeCover G vs es :=
    List.mem_append_left _ (List.mem_map.mpr ⟨v, hv v, rfl⟩)
  have hcover : Covers 1 (edgeCover G vs es) := by
    refine ⟨?_, fun v => ⟨G.singletonSubgraph v, hvmem v, by simp⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with hvH | heH
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hvH
        exact singletonDepth G v 1
      · obtain ⟨⟨⟨v, w⟩, hadj⟩, _, rfl⟩ := List.mem_map.mp heH
        let r : (G.subgraphOfAdj hadj).verts := ⟨v, by simp⟩
        refine ⟨IsTree.coe_subgraphOfAdj hadj, r, fun x => ?_⟩
        change (G.subgraphOfAdj hadj).coe.edist r x ≤ 1
        apply edist_le_one_iff_adj_or_eq.mpr
        have h := x.property
        change x.val ∈ ({v, w} : Set V) at h
        rcases Set.mem_insert_iff.mp h with h | h
        · exact Or.inr (Subtype.ext h.symm)
        · have hw : x.val = w := Set.mem_singleton_iff.mp h
          refine Or.inl ?_
          change (G.subgraphOfAdj hadj).Adj v x.val
          rw [hw]
          exact subgraphOfAdj_adj_self hadj
    · intro v w h
      rcases he v w h with he' | he'
      · exact ⟨G.subgraphOfAdj h, List.mem_append_right _
          (List.mem_map.mpr ⟨⟨(v, w), h⟩, he', rfl⟩), subgraphOfAdj_adj_self h⟩
      · exact ⟨G.subgraphOfAdj h.symm, List.mem_append_right _
          (List.mem_map.mpr ⟨⟨(w, v), h.symm⟩, he', rfl⟩),
          (G.subgraphOfAdj h.symm).adj_symm (subgraphOfAdj_adj_self h.symm)⟩
  refine ⟨hcover, by simp [edgeCover], ?_⟩
  constructor
  · rintro ⟨L, hL⟩
    apply eq_bot_iff_forall_not_adj.mpr
    intro v w h
    obtain ⟨H, hHL, hh⟩ := hL.2.2 v w h
    obtain ⟨_, r, hr⟩ := hL.1 H hHL
    let v' : H.verts := ⟨v, H.edge_vert hh⟩
    let w' : H.verts := ⟨w, H.edge_vert (H.adj_symm hh)⟩
    have hv' : r = v' := edist_eq_zero_iff.mp (le_antisymm (hr v') (zero_le))
    have hw' : r = w' := edist_eq_zero_iff.mp (le_antisymm (hr w') (zero_le))
    exact h.ne (congrArg Subtype.val (hv'.symm.trans hw'))
  · intro hG
    refine ⟨vs.map G.singletonSubgraph, ?_, ?_, ?_⟩
    · intro H h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact singletonDepth G v 0
    · intro v
      exact ⟨G.singletonSubgraph v, List.mem_map.mpr ⟨v, hv v, rfl⟩, by simp⟩
    · intro v w h
      exact ((eq_bot_iff_forall_not_adj.mp hG) v w h).elim
