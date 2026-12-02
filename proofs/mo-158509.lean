import OMAStatements.S_mo_158509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  intro h
  have h2 := h.2 ![0, 0, 1, 1, 2] (by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩)
  simp [OMA.S_mo_158509.totalDistance, OMA.S_mo_158509.S₂, OMA.S_mo_158509.R,
    Fin.sum_univ_succ] at h2
  norm_num at h2
