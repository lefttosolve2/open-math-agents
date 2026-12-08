import OMAStatements.S_mo_137884

open OMA.S_mo_137884

theorem OMA.solution : type_of% @OMA.S_mo_137884.main := by
  have h_images : images = insert (0,0) candidates := by
    decide
  have h_card : candidates.card = 6 := by
    decide
  have h_support :
      ∀ v ∈ candidates, ∃ u ∈ weights, ∀ p ∈ images,
        p ≠ v → supports u p < supports u v := by
    intro v hv
    simp [candidates] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(2, -1), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
    · refine ⟨(-1, 2), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
    · refine ⟨(1, 1), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
    · refine ⟨(-2, 1), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
    · refine ⟨(1, -2), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
    · refine ⟨(-1, -1), ?_, ?_⟩
      · decide
      · intro p hp hne
        rw [h_images] at hp
        simp [candidates] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hne rfl).elim
          | norm_num [supports]
  have h_mem1 : (1, 0) ∈ candidates := by
    decide
  have h_mem2 : (-1, 0) ∈ candidates := by
    decide
  exact And.intro h_images
    (And.intro h_card
      (And.intro h_support
        (And.intro h_mem1 h_mem2)))
