import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    set s : ℝ := Real.sqrt 2
    have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have h2 : (1 + s) ^ 2 = 3 + 2 * s := by nlinarith
    have h4 : (1 + s) ^ 4 = 17 + 12 * s := by
      rw [show (1 + s) ^ 4 = ((1 + s) ^ 2) ^ 2 by ring, h2]
      nlinarith
    have hu : 9 * (1 - 2 * s) ^ 2 / (1 + s) ^ 4 = 2241 - 1584 * s := by
      rw [h4]
      have hden : 17 + 12 * s ≠ 0 := by linarith
      field_simp [hden]
      nlinarith
    constructor
    · rw [hu]
      nlinarith
    · field_simp [hs_ne]
      nlinarith
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h11a : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h11b : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have h11 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      rw [show Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 by ring,
        h11a, h11b]
    have hcalc : 256 * (3 * Real.sqrt (Real.sqrt 11) / 4) ^ 4 =
        81 * Real.sqrt (Real.sqrt 11) ^ 4 := by ring
    rw [hcalc, h11]
    norm_num
