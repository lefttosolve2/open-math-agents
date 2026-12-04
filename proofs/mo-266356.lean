import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, ?_⟩
  intro v
  obtain ⟨e₁, ⟨hi₁, hc₁⟩, hu₁⟩ := h v 1
  obtain ⟨e₂, ⟨hi₂, hc₂⟩, hu₂⟩ := h v 2
  refine ⟨e₁, e₂, ?_, hi₁, hi₂, ?_⟩
  · intro he
    rw [he, hc₂] at hc₁
    exact (by decide : (2 : Fin 3) ≠ 1) hc₁
  · have hcolors (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
      fin_cases c <;> decide
    intro e
    constructor
    · rintro ⟨hi, hn⟩
      rcases hcolors (color e) with hc | hc | hc
      · exact (hn hc).elim
      · exact Or.inl (hu₁ e ⟨hi, hc⟩)
      · exact Or.inr (hu₂ e ⟨hi, hc⟩)
    · rintro (rfl | rfl)
      · refine ⟨hi₁, ?_⟩
        rw [hc₁]
        decide
      · refine ⟨hi₂, ?_⟩
        rw [hc₂]
        decide
