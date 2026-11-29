import OMAStatements.S_arxiv_2207_02271

open OMA.S_arxiv_2207_02271
open scoped Sym2

private def disjointEdges (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem unique_neighbor (m : ℕ) (v a b : Fin m × Bool)
    (ha : (disjointEdges m).Adj v a) (hb : (disjointEdges m).Adj v b) : a = b := by
  refine Prod.ext (ha.1.symm.trans hb.1) ?_
  have h₁ := ha.2
  have h₂ := hb.2
  simpa using congrArg Bool.not ((Bool.eq_not_of_ne h₁).symm.trans (Bool.eq_not_of_ne h₂))

private theorem edges_card (m : ℕ) : (disjointEdges m).edgeSet.ncard = m := by
  let e (i : Fin m) : Sym2 (Fin m × Bool) := s((i, false), (i, true))
  have he : (disjointEdges m).edgeSet = Set.range e := by
    ext x
    induction x using Sym2.ind with
    | h v w =>
      rcases v with ⟨i, b⟩
      rcases w with ⟨j, c⟩
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨rfl, hn⟩
        cases b <;> cases c <;> simp_all [e, Sym2.eq_swap]
      · rintro ⟨k, hk⟩
        have hmem : e k ∈ (disjointEdges m).edgeSet :=
          (SimpleGraph.mem_edgeSet _).mpr ⟨rfl, Bool.false_ne_true⟩
        exact (SimpleGraph.mem_edgeSet _).mp (hk ▸ hmem)
  have hinj : Function.Injective e := by
    intro i j h
    have hi : s(i, i) = s(j, j) := congrArg (Sym2.map Prod.fst) h
    have hc := (Sym2.mk_eq_mk_iff (p := (i, i)) (q := (j, j))).mp hi
    exact hc.elim (congrArg Prod.fst) (congrArg Prod.fst)
  rw [he, Set.ncard_range_of_injective hinj, Nat.card_fin]

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02271.main := by
  intro m
  constructor
  · intro V _ G h
    let M : G.Subgraph :=
      { verts := G.support
        Adj := G.Adj
        adj_sub := fun ha => ha
        edge_vert := fun ha => (G.mem_support).mpr ⟨_, ha⟩
        symm := G.symm }
    have hm : M.IsMatching := by
      intro v hv
      obtain ⟨w, hw⟩ := (G.mem_support).mp hv
      exact ⟨w, hw, fun _ ha => h.2.1 _ _ _ ha hw⟩
    exact h.2.2 M hm
  · refine ⟨disjointEdges m, ⟨?_, unique_neighbor m, ?_⟩, edges_card m⟩
    · rw [SimpleGraph.cliqueFree_iff]
      refine ⟨fun f => ?_⟩
      have h₁ : (disjointEdges m).Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
      have h₂ : (disjointEdges m).Adj (f 0) (f 2) := f.toHom.map_rel (by decide)
      have hne : (1 : Fin 3) ≠ 2 := by decide
      exact hne (f.injective (unique_neighbor m _ _ _ h₁ h₂))
    · intro M _
      exact (Set.ncard_le_ncard M.edgeSet_subset).trans_eq (edges_card m)
