import OMAStatements.S_arxiv_1910_05932

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  classical
  intro G _ _ _ U hU
  by_cases h₁ : ∃ x : G, x ∉ U ∧ x+x ∈ U
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : ∃ x : G, x+x ∉ U ∧ x ∈ U
  · exact Or.inr (Or.inr (Or.inl h₂))
  have hdouble (x : G) : x+x ∈ U ↔ x ∈ U := by
    constructor
    · intro hx
      by_contra h
      exact h₁ ⟨x,h,hx⟩
    · intro hx
      by_contra h
      exact h₂ ⟨x,h,hx⟩
  by_cases hneg : ∃ x : G, x < 0 ∧ x ∈ U
  · obtain ⟨x,hx,hxU⟩ := hneg
    refine Or.inl ⟨x,hx,fun y hy => ?_⟩
    rcases le_total x y with h | h
    · exact hU (add_le_add_left h x) ((hdouble x).mpr hxU)
    · exact hU (add_le_add_right h y) ((hdouble y).mpr hy)
  by_cases hpos : ∃ x : G, 0 < x ∧ x ∉ U
  · obtain ⟨x,hx,hxU⟩ := hpos
    refine Or.inl ⟨-x,neg_neg_of_pos hx,fun y hy => ?_⟩
    have hh : x+x < y := by
      by_contra! hy'
      exact hxU ((hdouble x).mp (hU hy' hy))
    have hy' : y < y+(-x)+(y+(-x)) := by
      have h := add_lt_add_left hh (-x)
      have h' : x < y + -x := by simpa [add_assoc] using h
      have h'' := add_lt_add_right h' (y + -x)
      simpa [add_assoc,add_left_comm,add_comm] using h''
    exact (hdouble _).mp (hU hy'.le hy)
  have hpos' (x : G) (hx : 0 < x) : x ∈ U := by
    by_contra h
    exact hpos ⟨x,hx,h⟩
  have hneg' (x : G) (hx : x ∈ U) : 0 ≤ x := by
    by_contra! h
    exact hneg ⟨x,h,hx⟩
  right; right; right
  by_cases h0 : (0:G) ∈ U
  · right
    ext x
    exact ⟨hneg' x,fun hx => hU hx h0⟩
  · left
    ext x
    exact ⟨fun hx => lt_of_le_of_ne (hneg' x hx) (fun he => h0 (he.symm ▸ hx)), hpos' x⟩
