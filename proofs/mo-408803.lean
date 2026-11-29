import OMAStatements.S_mo_408803

theorem OMA.solution : type_of% @OMA.S_mo_408803.main := by
  refine ⟨-5, -3, -2, -2, ?_, -1, -2, 2, 0, ?_⟩
  · have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2_4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
      norm_num
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h3]
      norm_num
    dsimp [OMA.S_mo_408803.N, OMA.S_mo_408803.elt]
    rw [h6]
    push_cast
    ring_nf
    simp only [h2, h3, h2_4, h3_4]
    norm_num
  · have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [OMA.S_mo_408803.elt]
    rw [h6]
    push_cast
    ring_nf
    simp only [h2, h3]
    ring
