import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1
  rintro ⟨D, K, hD, h⟩
  have hDpos : (0:ℝ) < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  refine ⟨1 / (D:ℝ), one_div_pos.mpr hDpos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk m hm => ?_⟩
  obtain ⟨r, hr, hg⟩ := h k hk m hm
  refine ⟨r, ?_, hg⟩
  have hr' : (k:ℝ) ≤ (D:ℝ) * (r:ℝ) := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos]
  linarith [mul_comm (D:ℝ) (r:ℝ)]
