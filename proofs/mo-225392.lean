import OMAStatements.S_mo_225392

-- Problem: mo-225392
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
      show m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0
      exact ⟨h1, h2, h3⟩
    · intro hm
      have hm' : m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0 := hm
      exact ⟨show m.det = 1 ∧ m 1 0 = 0 from ⟨hm'.1, hm'.2.1⟩,
        show m.det = 1 ∧ m 0 1 = 0 from ⟨hm'.1, hm'.2.2⟩⟩
  · intro h
    have h1 : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      show (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat).det = 1 ∧ (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) 1 0 = 0
      constructor
      · simp [Matrix.det_fin_two]
      · simp
    rw [h] at h1
    have h2 : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) 0 1 = 0 := h1.2
    simp at h2
  · intro t ht
    have hd : (!![t, 0; 0, t⁻¹] : OMA.S_mo_225392.Mat).det = 1 := by
      simp [Matrix.det_fin_two, ht]
    exact ⟨show (!![t, 0; 0, t⁻¹] : OMA.S_mo_225392.Mat).det = 1 ∧ (!![t, 0; 0, t⁻¹] : OMA.S_mo_225392.Mat) 1 0 = 0
        from ⟨hd, by simp⟩,
      show (!![t, 0; 0, t⁻¹] : OMA.S_mo_225392.Mat).det = 1 ∧ (!![t, 0; 0, t⁻¹] : OMA.S_mo_225392.Mat) 0 1 = 0
        from ⟨hd, by simp⟩⟩
