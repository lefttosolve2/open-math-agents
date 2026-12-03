import OMAStatements.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  refine ⟨?_, ⟨5, 1, 7, 2, 11, by norm_num, by norm_num, by norm_num, le_refl _, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  intro m t r h1 h2
  generalize (2:ℤ) ^ r = a at *
  rcases le_total a t with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonpos (by linarith)]; omega
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonneg (by linarith)]; omega
