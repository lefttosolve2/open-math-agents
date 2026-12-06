import OMAStatements.S_arxiv_2005_08162

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ hdet det x
  have h1 : δ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hδ
  have hd : det ≠ 0 := mul_ne_zero h1 hdet
  constructor
  · rintro ⟨hx1, hx2⟩
    simp only [OMA.S_arxiv_2005_08162.closureBracket] at hx1 hx2
    ext
    · rw [eq_div_iff hd]
      linear_combination (t₂.1 + t₂.2 * δ) * hx1 - (t₁.1 + t₁.2 * δ) * hx2
    · rw [eq_div_iff hd]
      linear_combination -(t₂.1 * δ + t₂.2) * hx1 + (t₁.1 * δ + t₁.2) * hx2
  · rintro rfl
    simp only [OMA.S_arxiv_2005_08162.closureBracket]
    constructor <;> (field_simp; ring)
