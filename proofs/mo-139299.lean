import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · intro x y h
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [sq_nonneg (x - y)]
