import OMAStatements.S_mo_466305

namespace OMA.P_mo_466305

theorem solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h1 + hm1 - 2 * h0) / 2
    · linear_combination (hm1 - h1) / 2
    · linear_combination h0
  · rintro ⟨h1, h2, h3⟩ t
    linear_combination t ^ 2 * h1 - t * h2 + h3

end OMA.P_mo_466305

theorem OMA.solution : type_of% @OMA.S_mo_466305.main :=
  OMA.P_mo_466305.solution
