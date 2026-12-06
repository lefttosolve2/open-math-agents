import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp
    set s : ℝ := Real.sqrt 2
    have hs_pos : 0 < s := by positivity
    have h1s : 1 + s ≠ 0 := by positivity
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : s ^ 2 - 2 = 0 := sub_eq_zero.mpr hs2
    have hu : 9 * (1 - 2 * s) ^ 2 / (1 + s) ^ 4 = 2241 - 1584 * s := by
      field_simp
      linear_combination (1584 * s ^ 3 + 4095 * s ^ 2 + 3708 * s + 1116) * h2
    refine ⟨?_, ?_⟩
    · rw [hu]
      linear_combination 2509056 * h2
    · field_simp
      linear_combination -144 * h2
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · have h11 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      calc
        Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
        _ = Real.sqrt 11 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 11 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, h11]
    norm_num
