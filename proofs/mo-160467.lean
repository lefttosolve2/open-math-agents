import OMAStatements.S_mo_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have hid : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  set a₁ : ℂ := α ^ i - 1
  set b₁ : ℂ := β ^ i - 1
  set a₂ : ℂ := α ^ j - 1
  set b₂ : ℂ := β ^ j - 1
  have hsys : ∀ c₁ c₂ : ℂ,
      (c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) ↔
      (c₁ * a₁ + c₂ * b₁ = 0 ∧ c₁ * a₂ + c₂ * b₂ = 0) := by
    intro c₁ c₂
    dsimp [a₁, b₁, a₂, b₂]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  constructor
  · intro hdet
    by_cases ha2 : a₂ = 0
    · by_cases hb2 : b₂ = 0
      · by_cases ha1 : a₁ = 0
        · by_cases hb1 : b₁ = 0
          · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
            exact (hsys 1 0).mpr ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
          · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
            exact (hsys 1 0).mpr ⟨by simp [ha1], by simp [ha2]⟩
        · refine ⟨b₁, -a₁, Or.inr (neg_ne_zero.mpr ha1), ?_⟩
          exact (hsys b₁ (-a₁)).mpr ⟨by ring, by simp [ha2, hb2]⟩
      · refine ⟨b₂, -a₂, Or.inl hb2, ?_⟩
        exact (hsys b₂ (-a₂)).mpr ⟨by linear_combination hdet, by ring⟩
    · refine ⟨b₂, -a₂, Or.inr (neg_ne_zero.mpr ha2), ?_⟩
      exact (hsys b₂ (-a₂)).mpr ⟨by linear_combination hdet, by ring⟩
  · rintro ⟨c₁, c₂, hne, h12⟩
    obtain ⟨h1, h2⟩ := (hsys c₁ c₂).mp h12
    rcases hne with hc1 | hc2
    · have hmul : c₁ * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination b₂ * h1 - b₁ * h2
      exact (mul_eq_zero.mp hmul).resolve_left hc1
    · have hmul : c₂ * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination -a₂ * h1 + a₁ * h2
      exact (mul_eq_zero.mp hmul).resolve_left hc2
