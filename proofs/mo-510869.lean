import OMAStatements.S_mo_510869

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-2, 2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · rintro ⟨r, hr⟩
    have h1 : (r : ℝ) ^ 2 = 2 := by
      have hq : r ^ 2 = 2 := by linarith [sq r]
      exact_mod_cast hq
    have h2 : |(r : ℝ)| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, h1]
    exact irrational_sqrt_two ⟨|r|, by push_cast; exact h2⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
