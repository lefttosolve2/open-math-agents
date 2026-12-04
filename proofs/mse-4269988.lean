import OMAStatements.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r h1 h2
    generalize (2 : ℤ) ^ r = a at h1 h2 ⊢
    rcases le_total a t with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      calc (2 : ℤ) ≤ t - a := by omega
        _ ≤ |t - a| := le_abs_self _
        _ = |a - t| := abs_sub_comm _ _
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      calc (2 : ℤ) ≤ a - t := by omega
        _ ≤ |a - t| := le_abs_self _
  · exact ⟨5, 1, 7, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
