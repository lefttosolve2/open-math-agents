import OMAStatements.S_mo_252973
import Mathlib

open OMA.S_mo_252973

theorem OMA.solution : type_of% @OMA.S_mo_252973.main := by
  intro p hp x₁ x₂ y₁ y₂ hx
  have := Fact.mk hp
  constructor
  · rintro ⟨r, h1, h2⟩
    rw [← h1, ← h2]; ring
  · intro h
    refine ⟨y₁ / x₁, ?_, ?_⟩
    · field_simp
    · field_simp
      rw [h]; ring
