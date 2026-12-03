import OMAStatements.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have h5 : (2*x+y) % 5 = 0 ∨ (2*x+y) % 5 = 2 ∨ (2*x+y) % 5 = 4 ∨ (2*x+y) % 5 = 1 ∨
      (2*x+y) % 5 = 3 := by omega
  rcases h5 with h | h | h | h | h
  · refine ⟨(0, (2*x+y)/5, (2*y-x)/5), ?_, ?_⟩
    · simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff]; omega
    · rintro ⟨r', i', j'⟩ hh
      fin_cases r' <;> simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff] at hh ⊢ <;> omega
  · refine ⟨(1, (2*(x-1)+y)/5, (2*y-(x-1))/5), ?_, ?_⟩
    · simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff]; omega
    · rintro ⟨r', i', j'⟩ hh
      fin_cases r' <;> simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff] at hh ⊢ <;> omega
  · refine ⟨(2, (2*(x-2)+y)/5, (2*y-(x-2))/5), ?_, ?_⟩
    · simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff]; omega
    · rintro ⟨r', i', j'⟩ hh
      fin_cases r' <;> simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff] at hh ⊢ <;> omega
  · refine ⟨(3, (2*x+(y-1))/5, (2*(y-1)-x)/5), ?_, ?_⟩
    · simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff]; omega
    · rintro ⟨r', i', j'⟩ hh
      fin_cases r' <;> simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff] at hh ⊢ <;> omega
  · refine ⟨(4, (2*(x-1)+(y-1))/5, (2*(y-1)-(x-1))/5), ?_, ?_⟩
    · simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff]; omega
    · rintro ⟨r', i', j'⟩ hh
      fin_cases r' <;> simp [OMA.S_mse_2076778.place, OMA.S_mse_2076778.cell, Prod.ext_iff] at hh ⊢ <;> omega
