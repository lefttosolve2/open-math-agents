import OMAStatements.S_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  have bounds (a b : ℝ) : |a| + s ≤ b ↔ a + s ≤ b ∧ -a + s ≤ b := by
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [bounds]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
