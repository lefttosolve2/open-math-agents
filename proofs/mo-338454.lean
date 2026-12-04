import OMAStatements.S_mo_338454
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have h1 : (-s).re < 0 := by simpa using neg_neg_of_pos hs
  have h2 : (-s-1).re < 0 := by simp; linarith
  have hi1 := integrableOn_exp_mul_complex_Ioi h1 0
  have hi2 := integrableOn_exp_mul_complex_Ioi h2 0
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  calc
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
        ∫ t : ℝ in Ioi 0, (Complex.exp ((-s)*t) - Complex.exp ((-s-1)*t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp
          have he : (-s-1)*(t : ℂ) = (-s)*(t : ℂ) + -(t : ℂ) := by ring
          rw [he, Complex.exp_add]
          ring
    _ = (-Complex.exp ((-s)*0) / (-s)) - (-Complex.exp ((-s-1)*0) / (-s-1)) := by
      rw [integral_sub hi1 hi2, integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2]
      simp only [Complex.ofReal_zero]
    _ = 1 / (s * (s+1)) := by
      simp only [mul_zero, Complex.exp_zero]
      have he : -s-1 = -(s+1) := by ring
      rw [he]
      simp only [neg_div_neg_eq]
      field_simp
      ring