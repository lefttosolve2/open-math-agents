import OMAReductions.R_oeis_a344845_R1

open OMA.S_oeis_a344845

theorem OMA.solution :
    OMA.R_oeis_a344845_R1.H1 := by
  intro hcore n hn
  have hnat : 3 * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast hcore n hn
  have hsq : (Real.sqrt (3 / 4) * (m n : ℝ)) ^ 2 < (a n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [Real.sqrt_nonneg (3 / 4 : ℝ), Nat.cast_nonneg (α := ℝ) (m n), Nat.cast_nonneg (α := ℝ) (a n)]
