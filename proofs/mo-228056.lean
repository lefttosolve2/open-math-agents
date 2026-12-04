import OMAStatements.S_mo_228056
import Mathlib

-- x = 0 gives the constant terms; x = 1 gives the coefficient sums.

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, rfl | rfl, h⟩
    · left; intro i; have := h i; simpa using this
    · right; intro i; have := h i; simpa using this
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simpa using h i⟩
    · exact ⟨1, Or.inr rfl, fun i => by simpa using h i⟩
