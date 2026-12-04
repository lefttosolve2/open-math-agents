import OMAReductions.R_Erdos734_erdos_734_R2

open Filter

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, hPBD, hlt, hbound⟩ := hn
  refine ⟨H, hPBD, hlt, fun t => ?_⟩
  have hsq : (({e ∈ H | e.card = t}.card : ℝ)) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hbound t
  have hle : (({e ∈ H | e.card = t}.card : ℝ)) ^ 2 ≤ ((Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ)) ^ 2 := by
    have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hC1 : (C : ℝ) ≤ (Real.sqrt (C : ℝ) + 1) ^ 2 := by
      have hs : (Real.sqrt (C : ℝ)) ^ 2 = (C : ℝ) := Real.sq_sqrt hCnn
      nlinarith [Real.sqrt_nonneg (C : ℝ)]
    calc (({e ∈ H | e.card = t}.card : ℝ)) ^ 2
        ≤ (C : ℝ) * (n : ℝ) := hsq
      _ ≤ (Real.sqrt (C : ℝ) + 1) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hC1 hnnn
      _ = (Real.sqrt (C : ℝ) + 1) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hnnn]
      _ = ((Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ)) ^ 2 := by ring
  have hy : 0 ≤ (Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ) := by positivity
  nlinarith [hy, Nat.cast_nonneg (α := ℝ) ({e ∈ H | e.card = t}.card)]
