import OMAStatements.S_arxiv_2611_25844

open OMA.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  have hR_pos : 0 < radius x := by
    unfold radius
    exact one_div_pos.mpr hsqrt_pos
  have hR_ne : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, zero_div, Real.sinc_zero,
      Complex.ofReal_one]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hsub : (radius x - -radius x : ℝ) = 2 * radius x := by ring
    rw [hsub]
    push_cast
    exact div_self (mul_ne_zero two_ne_zero hR_ne)
  · have harg_eq : z / Real.sqrt (1 - x ^ 2) = z * radius x := by
      unfold radius
      ring
    have harg_ne : z / Real.sqrt (1 - x ^ 2) ≠ 0 :=
      div_ne_zero hz (ne_of_gt hsqrt_pos)
    rw [Real.sinc_of_ne_zero harg_ne, harg_eq]
    set c : ℂ := (z : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) Complex.I_ne_zero
    have hderiv : ∀ ξ ∈ Set.uIcc (-radius x) (radius x),
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((z * ξ : ℝ) * Complex.I)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) ξ := h1.const_mul c
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (ξ : ℂ)) * (c * 1)) ξ := h2.cexp
      have h4 := h3.div_const c
      have harg : (z * ξ : ℝ) * Complex.I = c * (ξ : ℂ) := by
        dsimp only [c]
        push_cast
        ring
      rw [mul_one, mul_div_cancel_right₀ _ hc_ne, ← harg] at h4
      exact h4
    have hint : IntervalIntegrable
        (fun ξ : ℝ => Complex.exp ((z * ξ : ℝ) * Complex.I)) MeasureTheory.volume
        (-radius x) (radius x) := by
      have hcont : Continuous (fun ξ : ℝ => Complex.exp ((z * ξ : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      exact hcont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin_eq : Complex.exp (c * (radius x : ℂ)) - Complex.exp (c * ((-radius x : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((z * radius x : ℝ) : ℂ) := by
      rw [Complex.sin]
      have ha : c * (radius x : ℂ) = ((z * radius x : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      have hb : c * ((-radius x : ℝ) : ℂ) = -(((z * radius x : ℝ) : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [ha, hb]
      have hneg : -((z * radius x : ℝ) : ℂ) * Complex.I = -(((z * radius x : ℝ) : ℂ) * Complex.I) := by
        ring
      rw [hneg]
      have hmul : 2 * Complex.I *
          ((Complex.exp (-(((z * radius x : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          (Complex.exp (-(((z * radius x : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I)) * (Complex.I * Complex.I) := by
        ring
      rw [hmul, Complex.I_mul_I]
      ring
    have hsub_div :
        (Complex.exp (c * (radius x : ℂ)) / c - Complex.exp (c * ((-radius x : ℝ) : ℂ)) / c) /
          (2 * (radius x : ℂ)) =
        (Complex.exp (c * (radius x : ℂ)) - Complex.exp (c * ((-radius x : ℝ) : ℂ))) /
          (c * (2 * (radius x : ℂ))) := by
      rw [← sub_div, div_div]
    rw [hsub_div, hsin_eq]
    rw [Complex.ofReal_div, Complex.ofReal_sin]
    have hz_ne_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    dsimp only [c]
    push_cast
    field_simp [hz_ne_c, hR_ne, Complex.I_ne_zero]
