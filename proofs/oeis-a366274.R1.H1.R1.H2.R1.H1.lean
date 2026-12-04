import OMAReductions.R_oeis_a366274_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a366274_R1_H1_R1_H2_R1.H1 := by
  intro h x hx
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hl_pos : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos hx1
  have hl3_pos : (0 : ℝ) < (Real.log (x : ℝ)) ^ 3 := pow_pos hl_pos 3
  have hmain := h x hx
  have hlhs : (x : ℝ) / Real.log (x : ℝ) *
      (1 + 1 / Real.log (x : ℝ) + 2 / (Real.log (x : ℝ)) ^ 2) * (Real.log (x : ℝ)) ^ 3 =
      (x : ℝ) * ((Real.log (x : ℝ)) ^ 2 + Real.log (x : ℝ) + 2) := by
    field_simp [hl_pos.ne']
  nlinarith
