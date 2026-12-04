import OMAStatements.S_mo_194272

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  constructor
  · intro v hv
    by_cases h : 0 ≤ v
    · left
      rwa [abs_of_nonneg h] at hv
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hv
      omega
  · intro a b
    rw [Real.volume_Icc]
    rcases le_total (-a) b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (show 0 ≤ a + b by linarith)]
      congr 1
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (show a + b ≤ 0 by linarith)]
      congr 1
      ring
