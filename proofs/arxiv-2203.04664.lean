import OMAStatements.S_arxiv_2203_04664
import Mathlib

open SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G hT p
  constructor
  · intro hgreedy u v t huv hreach
    have hbridge : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
      isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic huv)
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image
      {w : V | ¬ (G.deleteEdges {s(u, v)}).Reachable u w} (fun w => dist (p w) (p t))
      (Set.toFinite _) ⟨v, hbridge⟩
    have hw' : ¬ (G.deleteEdges {s(u, v)}).Reachable u w := hw
    have hwt : w ≠ t := by
      intro h
      rw [h] at hw'
      exact hw' hreach
    obtain ⟨x, hwx, hx⟩ := hgreedy w t hwt
    have hxreach : (G.deleteEdges {s(u, v)}).Reachable u x := by
      by_contra hnot
      exact absurd (hmin x hnot) (not_le.2 hx)
    have hedge : s(x, w) = s(u, v) := by
      by_contra hne
      apply hw'
      refine hxreach.trans (Adj.reachable ?_)
      rw [deleteEdges_adj]
      exact ⟨hwx.symm, fun h => hne (Set.mem_singleton_iff.1 h)⟩
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, dist_comm (p t) (p x), dist_comm (p t) (p w)]
      exact hx
    · exfalso
      apply hw'
      rw [h2]
  · intro hhalf s t hst
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath s t
    cases q with
    | nil => exact absurd rfl hst
    | @cons _ u _ h q' =>
      rw [Walk.cons_isPath_iff] at hq
      refine ⟨u, h, ?_⟩
      have hreach : (G.deleteEdges {s(s, u)}).Reachable u t := by
        refine (q'.toDeleteEdges {s(s, u)} ?_).reachable
        intro e he hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        exact hq.2 (q'.fst_mem_support_of_mem_edges he)
      rw [Sym2.eq_swap] at hreach
      have h3 := hhalf u s t h.symm hreach
      rw [dist_comm (p u), dist_comm (p s)]
      exact h3
