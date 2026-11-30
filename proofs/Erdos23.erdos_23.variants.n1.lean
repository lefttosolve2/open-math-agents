import FormalConjectures.ErdosProblems.«23»

/-! Refinement of the existing neighborhood-cut proof. The complement of a
vertex and two of its neighbors has cardinality two. Every monochromatic edge
in the cut occupies that entire complement. If each vertex has degree at most
one, orient every matching edge from its smaller endpoint to its larger one. -/

open SimpleGraph

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G hg
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → Prop, ∀ x y a b,
      G.Adj x y → (c x ↔ c y) → G.Adj a b → (c a ↔ c b) → s(x,y) = s(a,b) := by
    by_cases H : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
    · obtain ⟨v,a,b,ha,hb,hab⟩ := H
      refine ⟨G.Adj v, fun x y z w hxy hx hzw hz => ?_⟩
      let t : Finset (Fin 5) := {v,a,b}ᶜ
      have pair (p q) (h : G.Adj p q) (i : G.Adj v p ↔ G.Adj v q) :
          s(p,q).toFinset = t := by
        rw [Sym2.toFinset_mk_eq]
        have n : ¬ G.Adj v p := fun j => hg _ (is3Clique_triple_iff.mpr ⟨j,i.mp j,h⟩)
        have := h.symm
        apply Finset.eq_of_subset_of_card_le <;>
          simp [t, Finset.insert_subset_iff, Finset.card_compl, ha.ne, hb.ne, hab, h.ne]
        grind
      exact Sym2.ext fun i => by simp only [← Sym2.mem_toFinset, pair _ _ hxy hx,
        pair _ _ hzw hz]
    · refine ⟨fun x => ∃ y, G.Adj x y ∧ x < y, fun x y a b h i _ _ => ?_⟩
      have := h.ne
      have := h.symm
      grind
  refine ⟨G ⊓ (⊤ : SimpleGraph Prop).comap c, inf_le_left, ?_, ?_⟩
  · simpa using (Coloring.mk c (fun h => h.2) :
      (G ⊓ (⊤ : SimpleGraph Prop).comap c).Coloring Prop).colorable
  · apply Finset.card_le_one.mpr
    rintro ⟨x,y⟩ h ⟨a,b⟩ i
    simp at h i
    exact hc x y a b h.1 (by grind) i.1 (by grind)
