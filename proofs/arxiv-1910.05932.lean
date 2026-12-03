import OMAStatements.S_arxiv_1910_05932

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  classical
  by_cases hshift : ∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U
  · exact Or.inl hshift
  right
  have escape (γ : Γ) (hγ : γ < 0) : ∃ x ∈ U, x + γ ∉ U := by
    by_contra h
    push Not at h
    exact hshift ⟨γ, hγ, h⟩
  by_cases hpos : ∃ a : Γ, 0 < a ∧ a ∉ U
  · obtain ⟨a, ha, haU⟩ := hpos
    obtain ⟨x, hx, hxU⟩ := escape (-a) (neg_neg_of_pos ha)
    left
    refine ⟨max (x + -a) a, ?_, ?_⟩
    · rcases max_cases (x + -a) a with h | h
      · rwa [h.1]
      · rwa [h.1]
    · apply hU _ hx
      calc
        x = (x + -a) + a := by abel
        _ ≤ max (x + -a) a + max (x + -a) a :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
  right
  by_cases hneg : ∃ a : Γ, a < 0 ∧ a ∈ U
  · obtain ⟨a, ha, haU⟩ := hneg
    obtain ⟨x, hx, hxU⟩ := escape a ha
    left
    refine ⟨min x a, ?_, ?_⟩
    · exact fun h => hxU (hU (add_le_add (min_le_left _ _) (min_le_right _ _)) h)
    · rcases min_cases x a with h | h
      · rwa [h.1]
      · rwa [h.1]
  right
  push Not at hpos hneg
  by_cases hzero : (0 : Γ) ∈ U
  · right
    ext x
    exact ⟨fun hx => le_of_not_gt (fun h => hneg x h hx), fun hx => hU hx hzero⟩
  · left
    ext x
    exact ⟨fun hx => lt_of_not_ge (fun h => hzero (hU h hx)), hpos x⟩
