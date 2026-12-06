import OMAReductions.R_oeis_a344845_R1

open OMA.S_oeis_a344845 in
theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have h2 : (3 : ℝ) * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast h1
  have ha : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt (3 / 4) * (m n : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hsq : (Real.sqrt (3 / 4) * (m n : ℝ)) ^ 2 = 3 / 4 * (m n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlt : (Real.sqrt (3 / 4) * (m n : ℝ)) ^ 2 < (a n : ℝ) ^ 2 := by
    rw [hsq]
    linarith
  nlinarith [hlt, hs, ha]
