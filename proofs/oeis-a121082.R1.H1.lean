import OMAReductions.R_oeis_a121082_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a121082_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  generalize OMA.S_oeis_a121082.tripleCount (10 ^ n) = T at h1 ⊢
  have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h4 : ((((k : ℤ) + 1) * |8 * ((T : ℕ) : ℤ) - 1 * (((10 ^ n) : ℕ) : ℤ)| : ℤ) : ℝ)
      < ((8 * (((10 ^ n) : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr h1
  have h2 : ((k : ℝ) + 1) * |8 * (T : ℝ) - (10 : ℝ) ^ n| < 8 * (10 : ℝ) ^ n := by
    push_cast at h4
    simpa using h4
  rw [Real.dist_eq]
  have heq : (T : ℝ) / (10 : ℝ) ^ n - 1 / 8
      = (8 * (T : ℝ) - (10 : ℝ) ^ n) / (8 * (10 : ℝ) ^ n) := by
    rw [div_sub_div _ _ (ne_of_gt hpos) (by norm_num : (8 : ℝ) ≠ 0)]
    congr 1 <;> ring
  have h8 : (0 : ℝ) < 8 * (10 : ℝ) ^ n := by positivity
  rw [heq, abs_div, abs_of_pos h8]
  calc |8 * (T : ℝ) - (10 : ℝ) ^ n| / (8 * (10 : ℝ) ^ n) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ h8 hk1]
        have h5 : |8 * (T : ℝ) - (10 : ℝ) ^ n| * ((k : ℝ) + 1)
            = ((k : ℝ) + 1) * |8 * (T : ℝ) - (10 : ℝ) ^ n| := mul_comm _ _
        rw [h5, one_mul]
        exact h2
    _ < ε := hk
