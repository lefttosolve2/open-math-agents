import OMAStatements.S_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  constructor
  · constructor
    · intro h
      have h₁ := congrArg Prod.fst (h 1 0 0 1)
      have h₂ := congrArg Prod.snd (h 1 0 0 1)
      change q * (1 * 1 - 0 * 0) = 0 at h₁
      dsimp only at h₂
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ a b c d
      apply Prod.ext <;> dsimp only <;> ring
  · constructor
    · intro a b
      constructor
      · intro h
        exact ⟨by simpa using h 0 1, by simpa using h 1 0⟩
      · rintro ⟨rfl, rfl⟩ c d
        ring
    · intro a b
      apply Prod.ext <;> dsimp only <;> ring
