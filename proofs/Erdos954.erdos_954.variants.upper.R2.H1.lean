import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj0 : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hjpos : 0 < j := by exact_mod_cast hj0
  filter_upwards [h j hjpos] with x hx
  have hx' : (j : ℝ) * (Erdos954.solutionCount x : ℝ) ≤ ((j : ℝ) + 1) * (x : ℝ) := by
    exact_mod_cast hx
  have hinv : 1 / (j : ℝ) ≤ ε := by
    rw [div_le_iff₀ hj0]
    rw [div_lt_iff₀ hε] at hj
    linarith
  have hS : (Erdos954.solutionCount x : ℝ) ≤ (1 + 1 / (j : ℝ)) * (x : ℝ) := by
    rw [show (1 + 1 / (j : ℝ)) * (x : ℝ) = ((j : ℝ) + 1) * (x : ℝ) / (j : ℝ) by
      field_simp]
    rw [le_div_iff₀ hj0]
    linarith
  calc (Erdos954.solutionCount x : ℝ) ≤ (1 + 1 / (j : ℝ)) * (x : ℝ) := hS
    _ ≤ (1 + ε) * (x : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg x)
      linarith
