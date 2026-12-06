import OMAStatements.S_arxiv_2008_11470

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add]
    norm_num
  · simp only [hz, ↓reduceIte]
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) hz
      exact_mod_cast Real.pi_ne_zero
    let F : ℝ → ℂ := fun r => Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ)) /
      (Complex.I * (Real.pi : ℂ) * z)
    have hderiv : ∀ r ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F (Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ))) r := by
      intro r _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * (Real.pi : ℂ) * z * (t : ℂ))
          (Complex.I * (Real.pi : ℂ) * z * 1) r := h1.const_mul _
      rw [mul_one] at h2
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (Real.pi : ℂ) * z * (t : ℂ)))
          (Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ)) *
            (Complex.I * (Real.pi : ℂ) * z)) r := h2.cexp
      have h4 := h3.div_const (Complex.I * (Real.pi : ℂ) * z)
      rwa [mul_div_cancel_right₀ _ hc] at h4
    have hint : IntervalIntegrable (fun r : ℝ => Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ)))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, Complex.sin]
    have hpi : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have he1 : Complex.I * (Real.pi : ℂ) * z = (Real.pi : ℂ) * z * Complex.I := by ring
    rw [he1, ← neg_mul]
    field_simp
    ring_nf
    simp [Complex.I_sq]
