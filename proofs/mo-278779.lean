import OMAStatements.S_mo_278779

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  constructor
  · intro E _ _ x y a h
    exact h a
  · intro a ha
    refine ⟨((1 : ℝ), (1 / 2 : ℝ)), ((0 : ℝ), (1 / (2 * a) : ℝ)), ?_, ?_⟩
    · have h1 : ((1 : ℝ), (1 / 2 : ℝ)) - a • ((0 : ℝ), (1 / (2 * a) : ℝ)) = (1, 0) := by
        ext
        · simp
        · simp; field_simp; ring
      have h2 : ((1 : ℝ), (1 / 2 : ℝ)) + a • ((0 : ℝ), (1 / (2 * a) : ℝ)) = (1, 1) := by
        ext
        · simp
        · simp; field_simp; ring
      rw [h1, h2]
      simp [Prod.norm_def]
    · intro hall
      have hbad := hall (2 * a)
      have h1 : ((1 : ℝ), (1 / 2 : ℝ)) - (2 * a) • ((0 : ℝ), (1 / (2 * a) : ℝ)) = (1, -1 / 2) := by
        ext
        · simp
        · simp; field_simp; ring
      have h2 : ((1 : ℝ), (1 / 2 : ℝ)) + (2 * a) • ((0 : ℝ), (1 / (2 * a) : ℝ)) = (1, 3 / 2) := by
        ext
        · simp
        · simp; field_simp; ring
      rw [h1, h2] at hbad
      simp only [Prod.norm_def, Real.norm_eq_abs] at hbad
      norm_num at hbad
