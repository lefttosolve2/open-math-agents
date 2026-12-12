import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R3_H1_R1

open SimpleGraph
open scoped Classical

/-- Extend a pruned embedding at the reserved vertex and classify its image edges. -/
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3_H1_R1.H2 := by
  intro V W G l p z g hlp hunique fresh
  let f (v : V) : W := if h : v = l then z else g ⟨v, h⟩
  have fl : f l = z := by simp [f]
  have fg (v : V) (h : v ≠ l) : f v = g ⟨v, h⟩ := by simp [f, h]
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = l
    · subst x
      by_contra hy
      exact fresh ⟨y, Ne.symm hy⟩ (by rw [← fg y (Ne.symm hy), ← hxy, fl])
    · by_cases hy : y = l
      · subst y
        exact (fresh ⟨x, hx⟩ (by rw [← fg x hx, hxy, fl])).elim
      · exact congrArg Subtype.val (g.injective (by simpa only [fg x hx, fg y hy] using hxy))
  let F : V ↪ W := ⟨f, hinj⟩
  refine ⟨F, fl, fg, ?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [Set.mem_union, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    constructor
    · intro he
      obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
      by_cases hx : x = l
      · subst x
        have hy := hunique y hxy
        subst y
        exact Or.inr (by change s(f l, f p) = s(f p, z); rw [fl, Sym2.eq_swap])
      · by_cases hy : y = l
        · subst y
          have hp := hunique x hxy.symm
          subst x
          exact Or.inr (by change s(f p, f l) = s(f p, z); rw [fl])
        · exact Or.inl ((map_adj _ _ _ _).mpr
            ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, (fg x hx).symm, (fg y hy).symm⟩)
    · rintro (he | he)
      · obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
        exact (map_adj _ _ _ _).mpr ⟨x.val, y.val, hxy, fg _ x.property, fg _ y.property⟩
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (map_adj _ _ _ _).mpr ⟨p, l, hlp.symm, rfl, fl⟩
        · exact (map_adj _ _ _ _).mpr ⟨l, p, hlp, fl, rfl⟩
