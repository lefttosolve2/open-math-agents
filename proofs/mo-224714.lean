import OMAStatements.S_mo_224714

open OMA.S_mo_224714

namespace OMA.X_mo_224714

theorem mem_tp {A B : Type} (a : A) (v : A ⊕ B) (hv : v ∈ treePart a) :
    v = Sum.inl a ∨ ∃ b, v = Sum.inr b := by
  rcases hv with h | h
  · exact Or.inl h
  · cases v with
    | inl x => simp at h
    | inr b => exact Or.inr ⟨b, rfl⟩

/-- In the induced graph, adjacent vertices are the center and a leaf. -/
theorem adj_cases {A B : Type} (a : A) (u v : treePart (B := B) a)
    (h : ((completeBipartiteGraph A B).induce (treePart a)).Adj u v) :
    (u.1 = Sum.inl a ∧ ∃ b, v.1 = Sum.inr b) ∨ (v.1 = Sum.inl a ∧ ∃ b, u.1 = Sum.inr b) := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
    completeBipartiteGraph_adj] at h
  rcases mem_tp a u hu with rfl | ⟨b, rfl⟩ <;> rcases mem_tp a v hv with rfl | ⟨b', rfl⟩
  · simp at h
  · exact Or.inl ⟨rfl, b', rfl⟩
  · exact Or.inr ⟨rfl, b, rfl⟩
  · simp at h

theorem leaf_bridge {A B : Type} (a : A) (u v : treePart (B := B) a)
    (huv : ((completeBipartiteGraph A B).induce (treePart a)).Adj u v)
    (hu : u.1 = Sum.inl a) (b : B) (hv : v.1 = Sum.inr b) :
    ((completeBipartiteGraph A B).induce (treePart a)).IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨p⟩ := hr.symm
  cases p with
  | nil => rw [hu] at hv; simp at hv
  | @cons _ w _ h _ =>
    rw [SimpleGraph.deleteEdges_adj] at h
    obtain ⟨h1, h2⟩ := h
    rcases adj_cases a _ _ h1 with ⟨h3, _⟩ | ⟨h3, _⟩
    · rw [hv] at h3; simp at h3
    · apply h2
      have : w = u := Subtype.ext (h3.trans hu.symm)
      subst this
      simp [Sym2.eq_swap]

end OMA.X_mo_224714

open OMA.X_mo_224714 in
theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let c : treePart (B := B) a := ⟨Sum.inl a, Or.inl rfl⟩
    have : Nonempty (treePart (B := B) a) := ⟨c⟩
    refine SimpleGraph.Connected.mk ?_
    have key : ∀ v : treePart (B := B) a,
        ((completeBipartiteGraph A B).induce (treePart a)).Reachable c v := by
      intro ⟨v, hv⟩
      rcases mem_tp a v hv with rfl | ⟨b, rfl⟩
      · rfl
      · apply SimpleGraph.Adj.reachable
        simp [c]
    intro u v
    exact (key u).symm.trans (key v)
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v h
    rcases adj_cases a u v h with ⟨hu, b, hv⟩ | ⟨hv, b, hu⟩
    · exact leaf_bridge a u v h hu b hv
    · rw [Sym2.eq_swap]
      exact leaf_bridge a v u h.symm hv b hu
  · intro x hx y hy hxy
    simp only [treePart, Set.mem_ofPred_eq, not_or] at hx hy
    rw [completeBipartiteGraph_adj] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h, _⟩
    · exact hy.2 h
    · exact hx.2 h
