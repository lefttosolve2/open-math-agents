import OMAStatements.S_mo_193974

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193974.main) := by
  intro h
  have h1 : Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) = Real.cos (2 * (Real.pi / 5)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have h2 : Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) = Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have key : ((-1 : ℚ) : ℝ) * Real.sin (Real.pi * ((1 / 10 : ℚ) : ℝ)) +
      ((1 : ℚ) : ℝ) * Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) + ((-1 / 2 : ℚ) : ℝ) = 0 := by
    rw [h1, h2, Real.cos_two_mul, Real.cos_pi_div_five]
    push_cast
    nlinarith [h5]
  have := h (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨-1, 1, -1 / 2, Or.inl (by norm_num), key⟩
  norm_num at this
