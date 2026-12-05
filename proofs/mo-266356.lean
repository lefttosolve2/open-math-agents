import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  constructor
  · intro v
    exact h v 0
  · intro v
    obtain ⟨e₁, ⟨h₁, c₁⟩, u₁⟩ := h v 1
    obtain ⟨e₂, ⟨h₂, c₂⟩, u₂⟩ := h v 2
    have hne : e₁ ≠ e₂ := by intro he; subst e₂; simp_all
    refine ⟨e₁, e₂, hne, h₁, h₂, ?_⟩
    intro e
    constructor
    · rintro ⟨he, hc⟩
      have ht : color e = 1 ∨ color e = 2 := by
        generalize hh : color e = c at *
        fin_cases c <;> simp_all
      rcases ht with ht | ht
      · left; exact u₁ e ⟨he, ht⟩
      · right; exact u₂ e ⟨he, ht⟩
    · rintro (rfl | rfl) <;> simp_all