import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1.H1
  rintro ⟨C, K, hC, h⟩
  have hC' : (0:ℝ) < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  refine ⟨1 / (C:ℝ), one_div_pos.mpr hC', ?_⟩
  filter_upwards [Filter.eventually_ge_atTop K] with k hk m hm
  obtain ⟨l, hkl, hl⟩ := h k hk m hm
  refine ⟨l, ?_, hl⟩
  have hkl' : (k:ℝ) ≤ (C:ℝ) * (l:ℝ) := by exact_mod_cast hkl
  rw [one_div, inv_mul_le_iff₀ hC']
  exact hkl'
