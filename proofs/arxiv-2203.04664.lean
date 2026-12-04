import OMAStatements.S_arxiv_2203_04664

namespace OMA.P_arxiv_2203_04664

open OMA.S_arxiv_2203_04664 SimpleGraph

theorem solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G htree p
  classical
  -- Key tree lemma: deleting an edge e = s(u, v) leaves u and v in disjoint components!
  have hnot_reach : ∀ {u v : V}, G.Adj u v → ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
    intro u v huv hreach
    obtain ⟨w⟩ := hreach
    let q := w.toPath.1
    have hq_path : q.IsPath := w.toPath.2
    let hq_G : G.Walk u v := q.mapLe (deleteEdges_le {s(u, v)})
    have hq_G_path : hq_G.IsPath := hq_path.mapLe (deleteEdges_le {s(u, v)})
    have hedge_not_mem : s(u, v) ∉ hq_G.edges := by
      intro hmem
      have hmem' : s(u, v) ∈ q.edges := by simpa [hq_G, Walk.mapLe] using hmem
      have hadj := q.adj_of_mem_edges hmem'
      rw [deleteEdges_adj] at hadj
      exact hadj.2 rfl
    have heq : hq_G = Walk.cons huv Walk.nil :=
      htree.existsUnique_path u v |>.unique hq_G_path (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]))
    rw [heq] at hedge_not_mem
    exact hedge_not_mem (by simp)
  constructor
  · -- (→) Greedy drawing implies half-plane criterion!
    intro hgreedy u v t huv hut
    -- Let C_v be the connected component of v in G \ {s(u, v)}!
    let H := G.deleteEdges {s(u, v)}
    let Cv : Finset V := Finset.univ.filter fun x => H.Reachable v x
    have hvCv : v ∈ Cv := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩
    obtain ⟨s, hsCv, hs_min⟩ := Cv.exists_min_image (fun x => dist (p x) (p t)) ⟨v, hvCv⟩
    have hs_reach : H.Reachable v s := (Finset.mem_filter.mp hsCv).2
    have hst : s ≠ t := by
      intro heq
      subst heq
      exact hnot_reach huv (hut.trans hs_reach.symm)
    obtain ⟨w, hsw, hdist_lt⟩ := hgreedy s t hst
    -- If s(s, w) ≠ s(u, v), then w ∈ Cv, contradicting minimality of s!
    have hedge_eq : s(s, w) = s(u, v) := by
      by_contra hne
      have hswH : H.Adj s w := deleteEdges_adj.mpr ⟨hsw, hne⟩
      have hwCv : w ∈ Cv :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs_reach.trans hswH.reachable⟩
      have hle := hs_min w hwCv
      linarith
    -- Since s(s, w) = s(u, v) and s ∈ Cv while u ∉ Cv, we must have s = v and w = u!
    have hcases := Sym2.eq_iff.mp hedge_eq
    rcases hcases with ⟨hsu, hvw⟩ | ⟨hsv, hwu⟩
    · subst hsu
      exact (hnot_reach huv hs_reach.symm).elim
    · rw [← hsv, ← hwu]
      rw [_root_.dist_comm (p t) (p w), _root_.dist_comm (p t) (p s)]
      exact hdist_lt
  · -- (←) Half-plane criterion implies greedy drawing!
    intro hhalf s t hst
    -- Take the unique path from s to t in G!
    obtain ⟨q, hq_path⟩ := (htree.existsUnique_path s t).exists
    cases q with
    | nil => exact (hst rfl).elim
    | @cons _ u _ hsu q' =>
      -- s - u - ... - t is a path, so q' does not use s(u, s)!
      have hq'_path : q'.IsPath := hq_path.of_cons
      have hs_not_mem : s ∉ q'.support := (Walk.cons_isPath_iff hsu q').mp hq_path |>.2
      have hq'_no_edge : ∀ e ∈ q'.edges, e ≠ s(u, s) := by
        intro e he hEq
        rw [hEq] at he
        exact hs_not_mem (Walk.fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap] at he))
      have hreach_ut : (G.deleteEdges {s(u, s)}).Reachable u t := by
        refine ⟨q'.transfer (G.deleteEdges {s(u, s)}) fun e he => ?_⟩
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q'.edges_subset_edgeSet he, hq'_no_edge e he⟩
      have hdist := hhalf u s t hsu.symm hreach_ut
      rw [_root_.dist_comm (p t) (p u), _root_.dist_comm (p t) (p s)] at hdist
      exact ⟨u, hsu, hdist⟩

end OMA.P_arxiv_2203_04664

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main :=
  OMA.P_arxiv_2203_04664.solution
