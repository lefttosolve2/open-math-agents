import OMAStatements.S_mo_228056

open OMA.S_mo_228056

namespace OMA.P_mo_228056
end OMA.P_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩ <;> subst hx
    · left; intro i; have := h i; ring_nf at this; linarith
    · right; intro i; have := h i; ring_nf at this; linarith
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by have := h i; simp [this]⟩
    · exact ⟨1, Or.inr rfl, fun i => by have := h i; linarith⟩
