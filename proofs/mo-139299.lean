import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨1 / Real.sqrt 2, ?_, ?_⟩
  · have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  · intro x y hxy
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) ^ 2 = 3 / 2 := by
      field_simp; linarith
    rw [hval]
    nlinarith [sq_nonneg (x - y)]
