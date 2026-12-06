import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1.H1 := by
  rintro ⟨C, N, -, h⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 3 * 2 ^ n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_natCast]
  exact_mod_cast h n hn
