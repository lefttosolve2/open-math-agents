import OMAStatements.S_arxiv_2008_11470

open OMA.S_arxiv_2008_11470
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · rw [if_neg hz]
    set c : ℂ := Complex.I * (Real.pi : ℂ) * z
    have hc : c ≠ 0 := by
      simp [c, hz, Real.pi_ne_zero, Complex.I_ne_zero]
    have hF : ∀ r : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (r : ℂ))) r := by
      intro r
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c r := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (r : ℂ)) * c) r := h2.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h3.div_const c
    have hint : IntervalIntegrable (fun r : ℝ => Complex.exp (c * (r : ℂ)))
        MeasureTheory.volume (-1) 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-1) 1
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r) hint
    have hI' : (∫ r in (-1 : ℝ)..1, Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ))) =
        Complex.exp (c * ((1 : ℝ) : ℂ)) / c - Complex.exp (c * ((-1 : ℝ) : ℂ)) / c := by
      simpa [c, mul_assoc] using hI
    rw [hI']
    have hsin : Complex.sin ((Real.pi : ℂ) * z) =
        (Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) -
          Complex.exp (((Real.pi : ℂ) * z) * Complex.I)) * Complex.I / 2 := rfl
    rw [hsin]
    have hpi : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    have hc1 : c * ((1 : ℝ) : ℂ) = ((Real.pi : ℂ) * z) * Complex.I := by
      simp [c]; ring
    have hc2 : c * ((-1 : ℝ) : ℂ) = -((Real.pi : ℂ) * z) * Complex.I := by
      simp [c]; ring
    rw [hc1, hc2]
    dsimp [c] at hc ⊢
    field_simp [hc, hpi]
    ring_nf
    simp only [Complex.I_mul_I, Complex.I_sq]
    ring
