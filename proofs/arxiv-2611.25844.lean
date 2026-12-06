import OMAStatements.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1x : 0 < 1 - x ^ 2 := by
    have hx1 : -1 < x := hx.1
    have hx2 : x < 1 := hx.2
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  have hrad_pos : 0 < OMA.S_arxiv_2611_25844.radius x := by
    rw [OMA.S_arxiv_2611_25844.radius]
    positivity
  have hrad_ne : (OMA.S_arxiv_2611_25844.radius x : ℂ) ≠ 0 := by
    exact_mod_cast hrad_pos.ne'
  have hz_eq : z / Real.sqrt (1 - x ^ 2) = z * OMA.S_arxiv_2611_25844.radius x := by
    rw [OMA.S_arxiv_2611_25844.radius, div_eq_mul_one_div]
  rw [hz_eq]
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, Real.sinc_zero, Complex.ofReal_one]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul]
    simp [hrad_ne]
  · have hzr_ne : z * OMA.S_arxiv_2611_25844.radius x ≠ 0 := mul_ne_zero hz hrad_pos.ne'
    rw [Real.sinc_of_ne_zero hzr_ne]
    set r := OMA.S_arxiv_2611_25844.radius x
    have hzI_ne : (z : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) Complex.I_ne_zero
    have hderiv : ∀ ξ ∈ Set.uIcc (-r) r,
        HasDerivAt (fun t : ℝ => Complex.exp (((z : ℂ) * Complex.I) * (t : ℂ)) / ((z : ℂ) * Complex.I))
          (Complex.exp ((z * ξ : ℝ) * Complex.I)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun t : ℝ => ((z : ℂ) * Complex.I) * (t : ℂ))
          (((z : ℂ) * Complex.I) * 1) ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul ((z : ℂ) * Complex.I)
      have h2 := h1.cexp
      have h3 := h2.div_const ((z : ℂ) * Complex.I)
      rw [mul_one, mul_div_cancel_right₀ _ hzI_ne] at h3
      simpa [Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] using h3
    have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp ((z * ξ : ℝ) * Complex.I))
        MeasureTheory.volume (-r) r := by
      refine Continuous.intervalIntegrable ?_ (-r) r
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_sub : Complex.exp (((z : ℂ) * Complex.I) * (r : ℂ)) -
        Complex.exp (((z : ℂ) * Complex.I) * ((-r : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((z * r : ℝ) : ℂ) := by
      have hpos : ((z : ℂ) * Complex.I) * (r : ℂ) = ((z * r : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have hneg : ((z : ℂ) * Complex.I) * ((-r : ℝ) : ℂ) = (-((z * r : ℝ) : ℂ)) * Complex.I := by
        push_cast
        ring
      rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [← sub_div, hexp_sub]
    push_cast
    field_simp [hzI_ne, hrad_ne]
