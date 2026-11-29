import FormalConjectures.ErdosProblems.«151»

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  have bound (s) (hs : n.sqrt ≤ #s) (ht : G.IsCliqueTransversal sᶜ) :
      G.cliqueTransversalNumber ≤ n - n.sqrt :=
    le_trans (csInf_le' ⟨sᶜ, ht, rfl⟩) (by simpa [card_compl] using Nat.sub_le_sub_left hs n)
  by_cases h : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · obtain ⟨v, hv⟩ := h
    refine bound _ hv fun t ht => by_contra fun hm => ?_
    simp at hm
    exact G.irrefl (hm v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => hm w hw)
      (subset_insert v t) (mem_insert_self v t)))
  · push Not at h
    obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
    have cover : univ ⊆ s.biUnion fun v => insert v (G.neighborFinset v) := fun w _ => by
      simp only [mem_biUnion, mem_insert, mem_neighborFinset]
      by_contra! hw
      exact (hw w ((hs.isMaximalIndepSet s).2
        (Set.Pairwise.insert hs.isIndepSet fun v hv _ =>
          ⟨fun ha => (hw v hv).2 ha.symm, (hw v hv).2⟩) (by simp) (by simp))).1 rfl
    have : n ≤ #s * n.sqrt := by
      simpa using (card_le_card cover).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (h v))
    refine bound s (by by_contra! hlt; nlinarith [Nat.sqrt_le n]) fun t ht => ?_
    simp
    by_contra! h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 ht.2
    exact hs.isIndepSet (h a ha) (h b hb) hab (ht.1.1 ha hb hab)
