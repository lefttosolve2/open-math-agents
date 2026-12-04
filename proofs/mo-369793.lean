import OMAStatements.S_mo_369793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
  simp only [OMA.S_mo_369793.step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    subst h3 h4
    exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨⟨h3, h4⟩, h1, h2⟩
    subst h3 h4
    exact ⟨⟨h1, h2⟩, rfl, rfl⟩
