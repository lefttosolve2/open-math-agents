import OMAReductions.R_oeis_a366274_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a366274_R1_H1_R1_H2_R1.H1 := by
  intro h x hx
  have hh := h x hx
  have hx1 : (1 : ℝ) < (x : ℝ) := by
    have : (88784 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  have e : (x : ℝ) / Real.log x * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2)
      = (x : ℝ) * ((Real.log x) ^ 2 + Real.log x + 2) / (Real.log x) ^ 3 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  exact hh
