import OMAReductions.R_oeis_a344845_R1

open OMA.S_oeis_a344845 in
theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have hc : (3 : ℝ) * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast h1
  have hm : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  have heq : Real.sqrt (3 / 4) * (m n : ℝ) = Real.sqrt (3 / 4 * (m n : ℝ) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm]
  rw [heq, ← Real.sqrt_sq ha]
  apply Real.sqrt_lt_sqrt (by positivity)
  linarith
