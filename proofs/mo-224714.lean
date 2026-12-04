import OMAStatements.S_mo_224714
import Mathlib
open SimpleGraph OMA.S_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  let c : treePart (B := B) a := ⟨.inl a, Or.inl rfl⟩
  let G := (completeBipartiteGraph A B).induce (treePart a)
  have hG : G = starGraph c := by
    ext ⟨x,hx⟩ ⟨y,hy⟩
    change ((completeBipartiteGraph A B).Adj x y) ↔ (starGraph c).Adj _ _
    rw [starGraph_adj]
    cases x <;> cases y <;> simp_all [treePart, Set.mem_setOf_eq, completeBipartiteGraph, c, Subtype.ext_iff]
    intros
    all_goals simp_all [c, G, treePart]
  have ht : G.IsTree := hG ▸ isTree_starGraph c
  refine ⟨ht, ?_⟩
  intro x hx y hy
  cases x <;> cases y <;> simp_all [treePart, completeBipartiteGraph]
