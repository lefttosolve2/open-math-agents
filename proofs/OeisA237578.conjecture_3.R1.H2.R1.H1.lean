import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA237578_conjecture_3_R1_H2_R1.H1 := by
  intro h n hn
  obtain ⟨k, hkpos, hsq, hprime⟩ := h n hn
  refine ⟨k, hkpos, ?_, hprime⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hk3 : k ≤ 3
  · have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    linarith
  · have hge3 : 3 ≤ k := by omega
    have hsqR : (((k - 3 : ℕ) : ℝ)) ^ 2 < (3 * Real.sqrt (n : ℝ)) ^ 2 := by
      have h1 : (((k - 3 : ℕ) : ℝ)) ^ 2 < 9 * (n : ℝ) := by exact_mod_cast hsq
      have h2 : (3 * Real.sqrt (n : ℝ)) ^ 2 = 9 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        norm_num
      linarith
    have hlt : ((k - 3 : ℕ) : ℝ) < 3 * Real.sqrt (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (k - 3)]
    have hcast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := Nat.cast_sub hge3
    linarith
