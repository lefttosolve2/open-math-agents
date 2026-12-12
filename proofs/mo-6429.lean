import OMAStatements.S_mo_6429
theorem OMA.solution : type_of% @OMA.S_mo_6429.main := fun h => by
  obtain ⟨A, hA⟩ := h (fun z => z) 2
  have h0 := hA 0 0
  have h1 := hA 1 1
  rw [Matrix.adjugate_fin_two] at h0 h1
  simp at h0 h1
  exact absurd (by linear_combination h1 - h0 : (1 : ℂ) = 4) (by norm_num)
