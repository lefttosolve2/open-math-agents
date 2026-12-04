import OMAStatements.S_arxiv_1910_05932

namespace D8Cut

lemma whole : ∀ {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (U : Set G),IsUpperSet U →
    (∃ g : G,g < 0 ∧ ∀ x ∈ U,x+g ∈ U) ∨
    (∃ g : G,g ∉ U ∧ g+g ∈ U) ∨
    (∃ g : G,g+g ∉ U ∧ g ∈ U) ∨ U=Set.Ioi 0 ∨ U=Set.Ici 0 := by
  intro G _ _ _ U hU
  classical
  by_cases hb : ∃ g : G,g ∉ U ∧ g+g ∈ U
  · exact Or.inr (Or.inl hb)
  by_cases hc : ∃ g : G,g+g ∉ U ∧ g ∈ U
  · exact Or.inr (Or.inr (Or.inl hc))
  have hd : ∀ x : G,x+x ∈ U ↔ x ∈ U := by
    intro x
    constructor
    · intro hx
      by_contra hn
      exact hb ⟨x,hn,hx⟩
    · intro hx
      by_contra hn
      exact hc ⟨x,hn,hx⟩
  have huadd : ∀ x ∈ U,∀ y ∈ U,x+y ∈ U := by
    intro x hx y hy
    rcases le_total x y with h | h
    · exact hU (add_le_add le_rfl h) ((hd x).2 hx)
    · exact hU (add_le_add h le_rfl) ((hd y).2 hy)
  have hladd : ∀ x : G,x ∉ U → ∀ y : G,y ∉ U → x+y ∉ U := by
    intro x hx y hy hxy
    rcases le_total x y with h | h
    · exact hy ((hd y).1 (hU (add_le_add h le_rfl) hxy))
    · exact hx ((hd x).1 (hU (add_le_add le_rfl h) hxy))
  by_cases hn : ∃ g : G,g < 0 ∧ g ∈ U
  · obtain ⟨g,hg,hgu⟩ := hn
    exact Or.inl ⟨g,hg,fun x hx => huadd x hx g hgu⟩
  by_cases hp : ∃ g : G,0 < g ∧ g ∉ U
  · obtain ⟨g,hg,hgu⟩ := hp
    refine Or.inl ⟨-g,neg_neg_of_pos hg,?_⟩
    intro x hx
    by_contra hnx
    have hnot := hladd (x+-g) hnx g hgu
    exact hnot (by simpa only [add_assoc,neg_add_cancel,add_zero] using hx)
  have hnonneg : ∀ x ∈ U,0 ≤ x := by
    intro x hx
    by_contra h
    exact hn ⟨x,lt_of_not_ge h,hx⟩
  have hpos : ∀ x : G,0 < x → x ∈ U := by
    intro x hx
    by_contra h
    exact hp ⟨x,hx,h⟩
  by_cases hz : (0 : G) ∈ U
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    ext x
    exact ⟨hnonneg x,fun hx => hU hx hz⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    ext x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        intro he
        apply hz
        simpa only [he] using hx
      exact lt_of_le_of_ne (hnonneg x hx) (Ne.symm hx0)
    · exact hpos x

end D8Cut

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := D8Cut.whole
