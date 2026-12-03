import OMAStatements.S_mo_224714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  refine ⟨?_, ?_⟩
  · have hr : (Sum.inl a : A ⊕ B) ∈ OMA.S_mo_224714.treePart a := Or.inl rfl
    have e : (completeBipartiteGraph A B).induce (OMA.S_mo_224714.treePart a) =
        SimpleGraph.starGraph ⟨Sum.inl a, hr⟩ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rw [SimpleGraph.starGraph_adj]
      simp only [SimpleGraph.comap_adj, SimpleGraph.induce, Function.Embedding.subtype_apply,
        completeBipartiteGraph_adj, ne_eq, Subtype.mk.injEq]
      simp only [OMA.S_mo_224714.treePart, Set.mem_setOf_eq] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · cases y with
        | inl y => simp at hy
        | inr y => simp
      · cases x with
        | inl x => simp at hx
        | inr x => simp
      · cases x with
        | inl x => simp at hx
        | inr x => cases y with
          | inl y => simp at hy
          | inr y => simp
    rw [e]; exact SimpleGraph.isTree_starGraph _
  · intro x hx y hy hadj
    simp only [OMA.S_mo_224714.treePart, Set.mem_setOf_eq, not_or] at hx hy
    cases x with
    | inr x => simp at hx
    | inl x => cases y with
      | inr y => simp at hy
      | inl y => simp at hadj

