import OMAStatements.S_mo_266356

namespace OMA.P_mo_266356

theorem solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e₁, ⟨hi1, hc1⟩, hu1⟩ := h v 1
  obtain ⟨e₂, ⟨hi2, hc2⟩, hu2⟩ := h v 2
  have hne : e₁ ≠ e₂ := by
    intro heq
    rw [heq, hc2] at hc1
    exact absurd hc1 (by decide)
  refine ⟨e₁, e₂, hne, hi1, hi2, fun e => ?_⟩
  constructor
  · rintro ⟨hie, hce⟩
    generalize hcol : color e = c
    fin_cases c
    · exact absurd hcol hce
    · exact Or.inl (hu1 e ⟨hie, hcol⟩)
    · exact Or.inr (hu2 e ⟨hie, hcol⟩)
  · rintro (rfl | rfl)
    · exact ⟨hi1, by rw [hc1]; decide⟩
    · exact ⟨hi2, by rw [hc2]; decide⟩

end OMA.P_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main :=
  OMA.P_mo_266356.solution
