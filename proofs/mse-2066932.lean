import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  dsimp only
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h11 : (Real.sqrt 11)^2 = 11 := Real.sq_sqrt (by norm_num)
  have h11p : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hden : (1 + Real.sqrt 2)^4 ≠ 0 := by positivity
    have h4exp : (1 + Real.sqrt 2)^4 = 17 + 12*Real.sqrt 2 := by
      have hsq : (1 + Real.sqrt 2)^2 = 3 + 2*Real.sqrt 2 := by nlinarith [h2]
      calc (1 + Real.sqrt 2)^4 = ((1 + Real.sqrt 2)^2)^2 := by ring
        _ = (3 + 2*Real.sqrt 2)^2 := by rw [hsq]
        _ = 17 + 12*Real.sqrt 2 := by nlinarith [h2]
    have hu : 9*(1-2*Real.sqrt 2)^2/(1+Real.sqrt 2)^4 = 2241 - 1584*Real.sqrt 2 := by
      rw [div_eq_iff hden, h4exp]
      nlinarith [h2]
    rw [hu]
    nlinarith [h2]
  · have hv : 3/(4*Real.sqrt 2)*(1+Real.sqrt 2) = (6+3*Real.sqrt 2)/8 := by
      have hs : Real.sqrt 2 ≠ 0 := ne_of_gt h2p
      field_simp
      nlinarith [h2]
    rw [hv]
    nlinarith [h2]
  · have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [h3]
  · have h7 : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith [h7]
  · have h4 : (Real.sqrt (Real.sqrt 11))^4 = 11 := by
      have h1 : (Real.sqrt (Real.sqrt 11))^2 = Real.sqrt 11 := Real.sq_sqrt (le_of_lt h11p)
      calc (Real.sqrt (Real.sqrt 11))^4
          = ((Real.sqrt (Real.sqrt 11))^2)^2 := by ring
        _ = (Real.sqrt 11)^2 := by rw [h1]
        _ = 11 := h11
    have hkey : 256 * (3 * Real.sqrt (Real.sqrt 11) / 4)^4
        = 81 * (Real.sqrt (Real.sqrt 11))^4 := by ring
    rw [hkey, h4]
    norm_num
