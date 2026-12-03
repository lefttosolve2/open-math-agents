import OMAStatements.S_arxiv_1910_05932

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
  have hA : ∀ x ∈ U, 0 ≤ x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    obtain ⟨y, hy, hxy⟩ := h1 x hneg
    have hm : min x y ∈ U := by
      rcases min_choice x y with h | h <;> rw [h] <;> assumption
    have hmm : min x y + min x y ∈ U := by
      by_contra hc
      exact h3 (min x y) hc hm
    have hle : min x y + min x y ≤ y + x := add_le_add (min_le_right x y) (min_le_left x y)
    exact hxy (hU hle hmm)
  have hB : ∀ p, 0 < p → p ∈ U := by
    intro p hp
    by_contra hpU
    obtain ⟨y, hy, hyp⟩ := h1 (-p) (neg_neg_of_pos hp)
    have hm : max (y + -p) p ∉ U := by
      rcases max_choice (y + -p) p with h | h <;> rw [h] <;> assumption
    have hmm := h2 (max (y + -p) p) hm
    have hle : y ≤ max (y + -p) p + max (y + -p) p := by
      have := add_le_add (le_max_left (y + -p) p) (le_max_right (y + -p) p)
      simpa using this
    exact hmm (hU hle hy)
  by_cases h0 : (0 : Γ) ∈ U
  · apply h5
    ext x
    exact ⟨fun hx => hA x hx, fun hx => hU hx h0⟩
  · apply h4
    ext x
    constructor
    · intro hx
      exact lt_of_le_of_ne (hA x hx) (fun h => h0 (h ▸ hx))
    · intro hx
      exact hB x hx
