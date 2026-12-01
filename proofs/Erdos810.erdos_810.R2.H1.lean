import OMAReductions.R_Erdos810_erdos_810_R2

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R2.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨1 / ((m:ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hm] with n hn
  obtain ⟨G, color, h1, h2⟩ := hn
  refine ⟨G, color, ?_, h2⟩
  have h3 : ((n:ℝ)) ^ 2 ≤ ((m:ℝ) + 1) * (G.edgeSet.ncard : ℝ) := by exact_mod_cast h1
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm1]
  linarith
