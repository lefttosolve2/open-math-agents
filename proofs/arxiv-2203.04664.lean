import OMAStatements.S_arxiv_2203_04664

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G htree p
  classical
  constructor
  · intro hgreedy u v t huv hut
    let D := G.deleteEdges {s(u, v)}
    have hbridge : ¬ D.Reachable u v :=
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic huv)
    have hvt : ¬ D.Reachable v t := fun h => hbridge (hut.trans h.symm)
    let side := Finset.univ.filter (fun x => D.Reachable v x)
    have hv : v ∈ side := Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl _⟩
    obtain ⟨x, hx, hmin⟩ :=
      Finset.exists_min_image side (fun z => dist (p z) (p t)) ⟨v, hv⟩
    have hvx : D.Reachable v x := (Finset.mem_filter.mp hx).2
    have hxt : x ≠ t := fun h => hvt (h ▸ hvx)
    obtain ⟨y, hxy, hlt⟩ := hgreedy x t hxt
    have hed : s(x, y) = s(u, v) := by
      by_contra h
      have hadj : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using h⟩
      have hy : y ∈ side := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hvx.trans hadj.reachable⟩
      exact (not_lt_of_ge (hmin y hy)) hlt
    rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hbridge hvx.symm).elim
    · simpa only [dist_comm (p t)] using hlt
  · intro hhalf s t hst
    obtain ⟨pwalk, hpath⟩ := htree.connected.exists_isPath s t
    cases pwalk with
    | nil => exact (hst rfl).elim
    | @cons _ u _ hsu tail =>
      have havoid : s(s, u) ∉ tail.edges :=
        (List.nodup_cons.mp hpath.isTrail.edges_nodup).1
      have hreach : (G.deleteEdges {s(u, s)}).Reachable u t := by
        rw [Sym2.eq_swap]
        exact reachable_deleteEdges_iff_exists_walk.mpr ⟨tail, havoid⟩
      exact ⟨u, hsu, by simpa only [dist_comm (p t)] using hhalf u s t hsu.symm hreach⟩
