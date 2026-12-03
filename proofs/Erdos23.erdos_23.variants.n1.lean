import FormalConjectures.ErdosProblems.«23»

-- Builds on the proof by @prajwalhendre.
-- Shorter proof by @leiwsng.
-- Color by adjacency to a vertex with two distinct neighbors. A monochromatic
-- edge then avoids those three vertices, leaving at most one such edge.
open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G hg
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → Prop, ∀ x y a b,
      G.Adj x y → (c x ↔ c y) → G.Adj a b → (c a ↔ c b) → s(x,y) = s(a,b) := by
    by_cases H : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
    · obtain ⟨v,a,b,ha,hb,hab⟩ := H
      refine ⟨G.Adj v, fun x y z w hxy hx hzw hz => ?_⟩
      have D : ∀ v a b x y z w : Fin 5, v ≠ a → v ≠ b → a ≠ b → x ≠ y → z ≠ w →
          {x,y} ⊆ ({v,a,b} : Finset _)ᶜ → {z,w} ⊆ ({v,a,b} : Finset _)ᶜ →
          s(x,y) = s(z,w) := by decide +kernel
      have off (p q) (h : G.Adj p q) (i : G.Adj v p ↔ G.Adj v q) :
          {p,q} ⊆ ({v,a,b} : Finset _)ᶜ := by
        have : ¬ G.Adj v p := fun j => hg _ (is3Clique_triple_iff.mpr ⟨j, i.mp j, h⟩)
        simp [insert_subset_iff] <;> grind [h.symm]
      exact D v a b x y z w ha.ne hb.ne hab hxy.ne hzw.ne (off x y hxy hx) (off z w hzw hz)
    · refine ⟨fun x => ∃ y, G.Adj x y ∧ x < y, fun _ _ _ _ h _ _ _ => ?_⟩
      grind [h.ne, h.symm]
  let H := G ⊓ (⊤ : SimpleGraph Prop).comap c
  refine ⟨H, inf_le_left, by simpa using (Coloring.mk (G := H) c fun h => h.2).colorable, ?_⟩
  apply card_le_one.mpr
  rintro ⟨x,y⟩ h ⟨a,b⟩ i
  simp [H] at h i
  apply hc <;> grind
