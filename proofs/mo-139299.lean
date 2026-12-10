import OMAStatements.S_mo_139299

/- Credit: @MattGaiser. Independent sum-of-squares argument for the exact
registered n=m=2 special case. Statement: @Genbox #91106. -/

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt 2 / 2, ?_, ?_⟩
  · nlinarith
  · intro x y hxy
    nlinarith [sq_nonneg (x-y)]
