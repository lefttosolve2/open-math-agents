import OMAStatements.S_arxiv_1812_05353

private theorem commonNeighbors_card {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : G ≃g G) (a b : V) :
    Fintype.card (G.commonNeighbors a b) = Fintype.card (G.commonNeighbors (e a) (e b)) := by
  apply Fintype.card_congr
  apply e.toEquiv.subtypeEquiv
  intro x
  change (G.Adj a x ∧ G.Adj b x) ↔ (G.Adj (e a) (e x) ∧ G.Adj (e b) (e x))
  rw [e.map_adj_iff, e.map_adj_iff]

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05353.main := by
  intro V _ G _ h
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd, hncd⟩, horbit⟩ := h
  refine ⟨G.degree a, Fintype.card (G.commonNeighbors a b),
    Fintype.card (G.commonNeighbors c d), ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro v
    obtain ⟨e, he, _⟩ := horbit v v a a (by simp) (by simp)
    rw [← G.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree, ← he]
    exact Fintype.card_congr (e.mapNeighborSet v)
  · intro u v huv
    obtain ⟨e, he, he'⟩ :=
      horbit u v a b (by simp [huv.ne, hab.ne]) (by simp [huv, hab])
    simpa only [he, he'] using commonNeighbors_card e u v
  · intro u v huv hnuv
    obtain ⟨e, he, he'⟩ :=
      horbit u v c d (by simp [huv, hcd]) (by simp [hnuv, hncd])
    simpa only [he, he'] using commonNeighbors_card e u v
