import OMAReductions.R_OeisA34693_exists_k_stronger_R2

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  intro h n hn
  obtain ⟨k, hk, hp⟩ := h n hn
  refine ⟨k, ?_, hp⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr0 : 0 ≤ Real.nthRoot 4 (n : ℝ) := by
    rw [Real.nthRoot_of_nonneg hn0]
    exact Real.rpow_nonneg hn0 _
  have hr4 : Real.nthRoot 4 (n : ℝ) ^ 4 = (n : ℝ) :=
    Real.pow_nthRoot _ (Or.inl ⟨by norm_num, hn0⟩)
  have hr3 : 0 ≤ Real.nthRoot 4 (n : ℝ) ^ 3 := pow_nonneg hr0 3
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [Nat.cast_zero]
    linarith
  · have hk1 : 1 ≤ k := by omega
    have hk' : ((k : ℝ) - 1) ^ 4 < (n : ℝ) ^ 3 := by
      have h0 : (((k - 1 : ℕ) : ℝ)) ^ 4 < ((n : ℝ)) ^ 3 := by exact_mod_cast hk
      rwa [Nat.cast_sub hk1, Nat.cast_one] at h0
    have h2 : ((k : ℝ) - 1) ^ 4 < (Real.nthRoot 4 (n : ℝ) ^ 3) ^ 4 := by
      calc ((k : ℝ) - 1) ^ 4 < (n : ℝ) ^ 3 := hk'
        _ = (Real.nthRoot 4 (n : ℝ) ^ 4) ^ 3 := by rw [hr4]
        _ = (Real.nthRoot 4 (n : ℝ) ^ 3) ^ 4 := by ring
    have h3 : (k : ℝ) - 1 < Real.nthRoot 4 (n : ℝ) ^ 3 :=
      lt_of_pow_lt_pow_left₀ 4 hr3 h2
    linarith
