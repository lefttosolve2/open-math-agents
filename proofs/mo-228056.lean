import OMAStatements.S_mo_228056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · left
      intro i
      have h2 := h i
      rw [hx] at h2
      simpa using h2
    · right
      intro i
      have h2 := h i
      rw [hx, one_pow, mul_one, mul_one] at h2
      exact h2
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simp [h i]⟩
    · exact ⟨1, Or.inr rfl, fun i => by rw [one_pow, mul_one, mul_one]; exact h i⟩
