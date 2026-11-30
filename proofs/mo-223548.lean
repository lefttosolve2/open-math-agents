import OMAStatements.S_mo_223548

/-!
Color each vertex by its part. A color class of any proper coloring lies in a
single part, because vertices in different parts are adjacent. So the vertices
receiving colors from a set `T` lie in at most `|T|` parts.
-/

namespace MO223548Proof

open OMA.S_mo_223548

theorem multipartite (m : ℕ) (V : Fin m → Type) [∀ i, Fintype (V i)] :
    ∃ κ : ((i : Fin m) × V i) → ℕ, IsProperColoring (SimpleGraph.completeMultipartiteGraph V) κ ∧
      ∀ κ' : ((i : Fin m) × V i) → ℕ,
        IsProperColoring (SimpleGraph.completeMultipartiteGraph V) κ' → Majorizes κ κ' := by
  classical
  have hadj : ∀ x y : (i : Fin m) × V i, x.1 ≠ y.1 →
      (SimpleGraph.completeMultipartiteGraph V).Adj x y := by
    intro x y h
    simpa [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap] using h
  refine ⟨fun x => x.1.val, ?_, ?_⟩
  · intro u v huv h
    have hne : u.1 ≠ v.1 := by
      simpa [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap] using huv
    exact hne (Fin.ext h)
  · intro κ' hκ' k T hT
    -- the part of the vertices of color `c`
    let g : ℕ → ℕ := fun c => if h : ∃ x, κ' x = c then (Classical.choose h).1.val else 0
    have hg : ∀ x, g (κ' x) = x.1.val := by
      intro x
      have h : ∃ y, κ' y = κ' x := ⟨x, rfl⟩
      simp only [g, dif_pos h]
      have hy := Classical.choose_spec h
      by_contra hne
      have hne' : (Classical.choose h).1 ≠ x.1 := fun e => hne (congrArg Fin.val e)
      exact hκ' _ _ (hadj _ _ hne') hy
    refine ⟨T.image g, le_trans Finset.card_image_le hT, ?_⟩
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Finset.mem_image.mpr ⟨κ' x, hx, hg x⟩

end MO223548Proof

theorem OMA.solution : type_of% @OMA.S_mo_223548.main := by
  intro m V _
  exact MO223548Proof.multipartite m V
