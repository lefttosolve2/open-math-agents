import OMAReductions.R_oeis_a344845_R1

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 : 3 * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 < 4 * (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    exact_mod_cast h n hn
  have s : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  apply lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _)
  rw [mul_pow, s]
  linarith
