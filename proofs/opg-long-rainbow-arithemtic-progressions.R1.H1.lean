import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, h⟩
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), (b : ℝ) + 1, one_div_pos.mpr ha', by positivity, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k hk
  have h1' : (k : ℝ) ^ 2
      ≤ (a : ℝ) * (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) := by
    exact_mod_cast h1
  have h2' : (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ)
      ≤ (b : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast h2
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  constructor
  · rw [one_div, inv_mul_le_iff₀ ha']
    exact h1'
  · linarith
