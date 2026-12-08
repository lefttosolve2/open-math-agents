import OMAStatements.S_mse_2066932

open OMA.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt h2pos
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hsq : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by
    nlinarith [h2]
  have hfour : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
    calc
      (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [hsq]
      _ = 17 + 12 * Real.sqrt 2 := by nlinarith [h2]
  have hu : 9 * (1 - 2 * Real.sqrt 2) ^ 2 / (1 + Real.sqrt 2) ^ 4 =
      2241 - 1584 * Real.sqrt 2 := by
    rw [hfour]
    have hne : 17 + 12 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h2]
  have hv : 3 / (4 * Real.sqrt 2) * (1 + Real.sqrt 2) =
      3 * (2 + Real.sqrt 2) / 8 := by
    field_simp [h2ne]
    nlinarith [h2]
  have h4sqrt11 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
    calc
      Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
      _ = Real.sqrt 11 ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg 11)]
      _ = 11 := h11
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hu]
    nlinarith [h2]
  · rw [hv]
    nlinarith [h2]
  · nlinarith [h3]
  · nlinarith [h7]
  · nlinarith [h4sqrt11]
