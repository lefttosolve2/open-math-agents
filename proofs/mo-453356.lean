import OMAStatements.S_mo_453356

namespace OMA.P_mo_453356

open OMA.S_mo_453356

theorem solution : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
    ∃ c d : ℂ, a*d-b*c=1 := by
  intro a b hab
  rcases hab with ha | hb
  · exact ⟨0, a⁻¹, by field_simp [ha]; ring⟩
  · exact ⟨-b⁻¹, 0, by field_simp [hb]; ring⟩

end OMA.P_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := OMA.P_mo_453356.solution
