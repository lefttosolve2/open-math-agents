import OMAStatements.S_mo_224714
import Mathlib.Combinatorics.SimpleGraph.Star
open OMA.S_mo_224714
namespace OMAAux_S_mo_224714

theorem main_aux : ∀ (A B : Type) (a : A),
    ((completeBipartiteGraph A B).induce (treePart a)).IsTree ∧
    (∀ x ∉ treePart a, ∀ y ∉ treePart a,
      ¬ (completeBipartiteGraph A B).Adj x y)  := by
  intro A B a
  refine ⟨?_, ?_⟩
  · have e : (completeBipartiteGraph A B).induce (treePart a) =
        SimpleGraph.starGraph (⟨Sum.inl a, Or.inl rfl⟩ : treePart a) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.comap_adj, SimpleGraph.starGraph_adj, Function.Embedding.coe_subtype,
        completeBipartiteGraph_adj, ne_eq, Subtype.mk.injEq]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · cases y with
        | inl _ => simp at hy
        | inr b => simp
      · cases x with
        | inl _ => simp at hx
        | inr b => simp
      · cases x with
        | inl _ => simp at hx
        | inr b =>
          cases y with
          | inl _ => simp at hy
          | inr c => simp [Subtype.ext_iff]
    rw [e]
    exact SimpleGraph.isTree_starGraph _
  · intro x hx y hy h
    have left : ∀ z : A ⊕ B, z ∉ treePart a → z.isLeft = true := by
      intro z hz
      cases z with
      | inl _ => rfl
      | inr _ => exact absurd (Or.inr rfl) hz
    have a1 := left x hx
    have a2 := left y hy
    cases x <;> cases y <;> simp at a1 a2 h
end OMAAux_S_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by exact @OMAAux_S_mo_224714.main_aux
