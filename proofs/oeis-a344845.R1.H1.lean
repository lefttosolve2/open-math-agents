import OMAReductions.R_oeis_a344845_R1

/-! If `a ≤ √(3/4)·m` with both sides nonnegative, squaring gives `a² ≤ (3/4)·m²`, that is
`4a² ≤ 3m²`, contradicting the integer core `3m² < 4a²`. -/

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have h2 : (3 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 < 4 * (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    exact_mod_cast h1
  have ha : (0 : ℝ) ≤ (OMA.S_oeis_a344845.a n : ℝ) := Nat.cast_nonneg _
  by_contra hcon
  push_neg at hcon
  have hsq : (OMA.S_oeis_a344845.a n : ℝ) ^ 2
      ≤ (Real.sqrt (3 / 4) * (OMA.S_oeis_a344845.m n : ℝ)) ^ 2 := by
    gcongr
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith
