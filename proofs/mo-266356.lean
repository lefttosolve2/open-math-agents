import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e₁, ⟨hi1, hc1⟩, hu1⟩ := h v 1
  obtain ⟨e₂, ⟨hi2, hc2⟩, hu2⟩ := h v 2
  have hne : e₁ ≠ e₂ := by
    intro heq
    subst heq
    rw [hc1] at hc2
    exact absurd hc2 (by decide)
  refine ⟨e₁, e₂, hne, hi1, hi2, fun e => ?_⟩
  constructor
  · rintro ⟨hie, hce⟩
    have hc : color e = 1 ∨ color e = 2 := by
      have hlt := (color e).isLt
      have h0 : (color e).val ≠ 0 := fun hz => hce (Fin.ext hz)
      have : (color e).val = 1 ∨ (color e).val = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    rcases hc with h1 | h2
    · exact Or.inl (hu1 e ⟨hie, h1⟩)
    · exact Or.inr (hu2 e ⟨hie, h2⟩)
  · rintro (rfl | rfl)
    · exact ⟨hi1, by rw [hc1]; decide⟩
    · exact ⟨hi2, by rw [hc2]; decide⟩
