import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  use 1 / Real.sqrt 2
  constructor
  · rw [hs]
    norm_num
  · intro x y hxy
    have hm : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [← pow_two]
      exact hs
    rw [hs, hm]
    have hbound : x * y ≤ 1 / 2 := by
      nlinarith [sq_nonneg (x - y)]
    nlinarith
