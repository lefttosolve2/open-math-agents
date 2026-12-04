import OMAReductions.R_Green69_green_69_R2

theorem OMA.solution : OMA.R_Green69_green_69_R2.H1 := by
  intro h k δ hδ
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm⟩ := h k a
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  intro A hA hP
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hδa : 1 < ((a : ℝ) + 1) * δ := by
    rw [div_lt_iff₀ ha1] at ha
    linarith
  have hcard : A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A := by
    have hsq : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := by positivity
    have : ((A.card ^ 2 : ℕ) : ℝ) ≤ (((a + 1) * Green69.numPairsWithThird A : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  obtain ⟨S, hS, hSc, hcub⟩ := hm A hA hcard
  refine ⟨S, hS, ?_, hcub⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc : (A.card : ℝ) ≤ ((m : ℝ) + 1) * S.card := by exact_mod_cast hSc
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm1]
  linarith
