import OMAStatements.S_mo_266356
import Mathlib

/- The colour-0 edge is the unique one by hypothesis; the edges of the other two colours are
distinct and are exactly the incident edges whose colour is not 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e₁, ⟨h1a, h1b⟩, u1⟩ := h v 1
  obtain ⟨e₂, ⟨h2a, h2b⟩, u2⟩ := h v 2
  have key : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
  refine ⟨e₁, e₂, ?_, h1a, h2a, fun e => ⟨fun hh => ?_, ?_⟩⟩
  · intro he
    rw [he, h2b] at h1b
    exact absurd h1b (by decide)
  · rcases key _ hh.2 with h' | h'
    · exact Or.inl (u1 e ⟨hh.1, h'⟩)
    · exact Or.inr (u2 e ⟨hh.1, h'⟩)
  · rintro (he | he)
    · rw [he]
      exact ⟨h1a, by rw [h1b]; decide⟩
    · rw [he]
      exact ⟨h2a, by rw [h2b]; decide⟩
