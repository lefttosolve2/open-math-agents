import OMAStatements.S_mo_338454

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have h₀ : (-s).re < 0 := by simpa using neg_neg_of_pos hs
  have h₁ : (-(s + 1)).re < 0 := by simp; linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    simpa using hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hfun : (fun t : ℝ => Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      fun t : ℝ => Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    funext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  rw [hfun, integral_sub (integrableOn_exp_mul_complex_Ioi h₀ 0)
    (integrableOn_exp_mul_complex_Ioi h₁ 0), integral_exp_mul_complex_Ioi h₀,
    integral_exp_mul_complex_Ioi h₁]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  field_simp [hs0, hs1] <;> ring
