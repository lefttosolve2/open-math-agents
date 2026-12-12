import OMAStatements.S_mo_51408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51408.main) := by
  intro hmain
  obtain ⟨p, hnonneg, _, _, hp0, _, _, _⟩ := hmain (-1) 0
  have h0 : 0 ≤ p 0 := hnonneg 0 ⟨le_refl 0, zero_le_one⟩
  linarith
