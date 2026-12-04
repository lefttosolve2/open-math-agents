import OMAStatements.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r hl hu
    rcases le_total ((2 : ℤ)^r) t with h | h
    · rw [min_eq_left h] at hl
      rw [max_eq_right h] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      omega
    · rw [min_eq_right h] at hl
      rw [max_eq_left h] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      omega
  · exact ⟨5, 1, 7, 2, 11, by decide⟩