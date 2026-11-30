import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  unfold OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1
  rintro ⟨a, b, ha, h⟩
  refine ⟨1 / a, b + 1, by positivity, by positivity, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k hk
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e1 : (k : ℝ) ^ 2 ≤ a * (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) := by
    exact_mod_cast h1
  have e2 : (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ≤ b * (k : ℝ) ^ 2 := by
    exact_mod_cast h2
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha']
    linarith
  · nlinarith [sq_nonneg (k : ℝ)]
