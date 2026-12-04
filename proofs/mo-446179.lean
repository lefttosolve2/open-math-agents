import OMAStatements.S_mo_446179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h1 := h 1 0 0 1
    rw [Prod.mk.injEq] at h1
    obtain ⟨h1a, h1b⟩ := h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ a b c d
    rw [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · intro a b
    constructor
    · intro h
      have h1 := h 0 1
      have h2 := h 1 0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩ c d
      ring
  · intro a b
    rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
