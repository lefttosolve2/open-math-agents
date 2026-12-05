import OMAStatements.S_mo_266356

-- Proof against a statement another account has sent (pull request 157683); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266356.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e₁, ⟨h1i, h1c⟩, h1u⟩ := h v 1
  obtain ⟨e₂, ⟨h2i, h2c⟩, h2u⟩ := h v 2
  refine ⟨e₁, e₂, ?_, h1i, h2i, ?_⟩
  · intro he; rw [he] at h1c; rw [h1c] at h2c; exact absurd h2c (by decide)
  · intro e
    constructor
    · rintro ⟨hi, hc⟩
      have : color e = 1 ∨ color e = 2 := by
        revert hc; generalize color e = c; revert c; decide
      rcases this with hc1 | hc2
      · exact Or.inl (h1u e ⟨hi, hc1⟩)
      · exact Or.inr (h2u e ⟨hi, hc2⟩)
    · rintro (rfl | rfl)
      · exact ⟨h1i, by rw [h1c]; decide⟩
      · exact ⟨h2i, by rw [h2c]; decide⟩
