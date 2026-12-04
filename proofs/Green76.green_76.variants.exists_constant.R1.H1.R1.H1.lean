import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  intro h
  obtain ⟨m, k, hm⟩ := h
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), ?_, k, ?_⟩
  · rw [div_lt_one hm1_pos]
    linarith
  · intro A
    obtain ⟨A', hcard, hhit⟩ := hm A
    refine ⟨A', ?_, hhit⟩
    have hcardR : ((m : ℝ) + 1) * (#A' : ℝ) ≤ (m : ℝ) * (#A : ℝ) := by
      exact_mod_cast hcard
    rw [div_mul_eq_mul_div, le_div_iff₀ hm1_pos]
    linarith
