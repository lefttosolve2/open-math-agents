import OMAStatements.S_mo_466305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm := h (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/2) * h1 + (1/2) * hm - h0
    · linear_combination (1/2) * hm - (1/2) * h1
    · linear_combination h0
  · rintro ⟨h1, h2, h3⟩ t
    linear_combination (t^2) * h1 - t * h2 + h3
