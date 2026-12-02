import OMAStatements.S_mo_486866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, not, ?_, ?_⟩
  · refine ⟨⟨fun p => (xor p.1 p.2, p.2), fun p => (xor p.1 p.2, p.2), ?_, ?_⟩, ?_⟩
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have h := he true
    simp only [id] at h
    cases hx : e true <;> simp [hx] at h

