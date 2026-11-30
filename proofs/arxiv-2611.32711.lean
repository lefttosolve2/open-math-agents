import OMAStatements.S_arxiv_2611_32711

open OMA.S_arxiv_2611_32711

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32711.main := by
  intro V _ G S H h T ⟨e⟩
  let J := H.comap e.symm.toEquiv
  have hJ : J ≤ G.induce T := by
    intro x y hxy
    exact e.symm.map_rel_iff.mp (h.1 hxy)
  have hIso : Nonempty (H ≃g J) := ⟨(SimpleGraph.Iso.comap e.symm.toEquiv H).symm⟩
  exact (h.2 T J hJ hIso).elim fun hST _ => hST