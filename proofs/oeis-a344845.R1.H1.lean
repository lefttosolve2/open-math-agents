import OMAReductions.R_oeis_a344845_R1

open OMA.S_oeis_a344845

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have hnat : ((3 * m n ^ 2 : ℕ) : ℝ) < ((4 * a n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h n hn
  push_cast at hnat
  have hsq : (Real.sqrt (3 / 4) * (m n : ℝ)) ^ 2 < (a n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq
