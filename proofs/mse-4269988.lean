import OMAStatements.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r h1 h2
    have hne : (2 ^ r : ℤ) ≠ t := by
      intro heq
      rw [heq] at h1 h2
      simp only [min_self, max_self] at h1 h2
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min (2 ^ r : ℤ) t = (2 ^ r : ℤ) := min_eq_left (le_of_lt hlt)
      have hmax : max (2 ^ r : ℤ) t = t := max_eq_right (le_of_lt hlt)
      simp only [hmin, hmax] at h1 h2
      have habs : |(2 ^ r : ℤ) - t| = t - 2 ^ r := by
        rw [abs_of_neg (by omega)]
        ring
      rw [habs]
      omega
    · have hmin : min (2 ^ r : ℤ) t = t := min_eq_right (le_of_lt hgt)
      have hmax : max (2 ^ r : ℤ) t = (2 ^ r : ℤ) := max_eq_left (le_of_lt hgt)
      simp only [hmin, hmax] at h1 h2
      have habs : |(2 ^ r : ℤ) - t| = (2 ^ r : ℤ) - t := by
        rw [abs_of_pos (by omega)]
      rw [habs]
      omega
  · refine ⟨5, 1, 7, 2, 11, ?_⟩
    norm_num
