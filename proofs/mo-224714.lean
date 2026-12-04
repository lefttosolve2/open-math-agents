import OMAStatements.S_mo_224714
import Mathlib

open SimpleGraph OMA.S_mo_224714

lemma mo224714_side {A B : Type} (x : A ⊕ B) (h1 : x.isLeft = true) (h2 : x.isRight = true) :
    False := by
  cases x <;> simp at h1 h2

lemma mo224714_bridge {A B : Type} (a : A) (v w : treePart (A := A) (B := B) a)
    (hv : v.1.isRight = true)
    (h : ((completeBipartiteGraph A B).induce (treePart a)).Adj v w) :
    ((completeBipartiteGraph A B).induce (treePart a)).IsBridge s(v, w) := by
  rw [isBridge_iff_forall_walk_mem_edges]
  intro p
  have key : ∀ x : treePart (A := A) (B := B) a,
      ((completeBipartiteGraph A B).induce (treePart a)).Adj v x → x.1 = Sum.inl a := by
    intro x hx
    rw [induce_adj, completeBipartiteGraph_adj] at hx
    rcases x with ⟨x, hxm⟩
    rcases hxm with hxm | hxm
    · exact hxm
    · rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (mo224714_side _ h1 hv).elim
      · exact (mo224714_side _ h2 hxm).elim
  cases p with
  | nil => exact absurd h (SimpleGraph.irrefl _)
  | @cons _ x _ h' p' =>
    have hxw : x = w := Subtype.ext ((key x h').trans (key w h).symm)
    subst hxw
    simp

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨Sum.inl a, Or.inl rfl⟩, ?_⟩
    rintro ⟨w, hw⟩
    rcases hw with hw | hw
    · subst hw
      exact Reachable.refl _
    · apply Adj.reachable
      rw [induce_adj, completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, hw⟩
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro v w h
    have h0 := h
    rw [induce_adj, completeBipartiteGraph_adj] at h0
    rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [Sym2.eq_swap]
      exact mo224714_bridge a w v h2 h.symm
    · exact mo224714_bridge a v w h1 h
  · intro x hx y hy hadj
    rw [completeBipartiteGraph_adj] at hadj
    rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hy (Or.inr h2)
    · exact hx (Or.inr h1)
