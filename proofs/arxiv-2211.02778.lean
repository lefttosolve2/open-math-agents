import OMAStatements.S_arxiv_2211_02778

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B penalty₁ penalty₂ _ hlt x₁ x₂ h₁ h₂
  have h1 := h₁ x₂
  have h2 := h₂ x₁
  have hmul : (penalty₂ - penalty₁) * B x₂ ≤ (penalty₂ - penalty₁) * B x₁ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlt)
