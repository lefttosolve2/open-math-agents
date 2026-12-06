import OMAStatements.S_arxiv_2105_02686

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx₀ hrec n hn hfn hfn1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have h1 := hrec m
  have h2 := hrec (m + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2
  have hD_mul : x₀ * (((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m - ((m : ℝ) + 1) * f (m + 1) ^ 2) =
      f (m + 1) * f m := by
    linear_combination f m * h2 - f (m + 1) * h1
  have hD_ne : ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m - ((m : ℝ) + 1) * f (m + 1) ^ 2 ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero] at hD_mul
    exact mul_ne_zero hfn hfn1 hD_mul.symm
  constructor
  · exact (eq_div_iff hD_ne).mpr hD_mul
  · refine (eq_div_iff hD_ne).mpr ?_
    linear_combination ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * h1 -
      ((m : ℝ) + 1) * f (m + 1) * h2
