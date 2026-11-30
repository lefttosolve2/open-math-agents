import FormalConjectures.ErdosProblems.«151»

/-! The square-root bound for clique transversals. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  have K (s : Finset (Fin n)) (hs : n.sqrt ≤ #s) (ht : G.IsCliqueTransversal sᶜ) :
      G.cliqueTransversalNumber ≤ n - n.sqrt :=
    le_trans (csInf_le' ⟨sᶜ, ht, rfl⟩) (by simp [card_compl]; omega)
  by_cases h : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · have ⟨v, hv⟩ := h
    refine K _ hv fun t ht => ?_
    by_contra! hm
    simp at hm
    exact G.irrefl (hm v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => hm w hw)
      (subset_insert ..) (mem_insert_self ..)))
  · simp at h
    have ⟨s, hs⟩ := G.maximumIndepSet_exists
    have hc : univ ⊆ s.biUnion fun v => insert v (G.neighborFinset v) := fun w _ => by
      by_contra hw
      simp at hw
      exact (hw w ((hs.isMaximalIndepSet s).2 (Set.Pairwise.insert hs.isIndepSet fun v hv _ =>
        ⟨(hw v hv).2 ∘ Adj.symm, (hw v hv).2⟩) (Set.subset_insert ..) (Set.mem_insert ..))).1 rfl
    have : n ≤ #s * n.sqrt := by
      simpa using (card_le_card hc).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (h v))
    refine K s (by by_contra! hlt; nlinarith [n.sqrt_le]) fun t ht => ?_
    simp
    by_contra! h
    have ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 ht.2
    exact hs.isIndepSet (h a ha) (h b hb) hab (ht.1.1 ha hb hab)