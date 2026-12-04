import OMAStatements.S_arxiv_2611_25844

namespace OMA.P_arxiv_2611_25844

open OMA.S_arxiv_2611_25844

theorem solution : ∀ (x z : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
    (∫ ξ in -radius x..radius x, Complex.exp ((z * ξ : ℝ) * Complex.I)) /
        (2 * (radius x : ℂ)) =
      (Real.sinc (z / Real.sqrt (1 - x ^ 2)) : ℂ) := by
  intro x z hx
  have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hrpos : 0 < radius x := div_pos one_pos (Real.sqrt_pos.mpr h1mx)
  have hrne : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, zero_div, Real.sinc_zero,
      Complex.ofReal_one]
    rw [Complex.real_smul, mul_one]
    have : ((radius x - -radius x : ℝ) : ℂ) = 2 * (radius x : ℂ) := by push_cast; ring
    rw [this, div_self (mul_ne_zero two_ne_zero hrne)]
  · have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hzi : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero hzc Complex.I_ne_zero
    have hderiv : ∀ ξ ∈ Set.uIcc (-radius x) (radius x),
        HasDerivAt (fun t : ℝ => Complex.exp ((z * t : ℝ) * Complex.I) / ((z : ℂ) * Complex.I))
          (Complex.exp ((z * ξ : ℝ) * Complex.I)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun t : ℝ => ((z : ℂ) * (t : ℂ)) * Complex.I) ((z : ℂ) * Complex.I) ξ := by
        have hid := Complex.ofRealCLM.hasDerivAt (x := ξ)
        have hm := ((hid.const_mul (z : ℂ)).mul_const Complex.I)
        simpa [Complex.ofRealCLM_apply] using hm
      have h2 := (h1.cexp).div_const ((z : ℂ) * Complex.I)
      have heq : (fun t : ℝ => Complex.exp (((z : ℂ) * (t : ℂ)) * Complex.I) / ((z : ℂ) * Complex.I)) =
          (fun t : ℝ => Complex.exp ((z * t : ℝ) * Complex.I) / ((z : ℂ) * Complex.I)) := by
        ext t; push_cast; rfl
      rw [heq] at h2
      refine h2.congr_deriv ?_
      push_cast
      field_simp [hzi]
    have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp ((z * ξ : ℝ) * Complex.I))
        MeasureTheory.volume (-radius x) (radius x) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have harg : z / Real.sqrt (1 - x ^ 2) = z * radius x := by
      unfold radius; ring
    rw [harg, Real.sinc_of_ne_zero (mul_ne_zero hz (ne_of_gt hrpos))]
    have hsin : Complex.exp ((z * radius x : ℝ) * Complex.I) -
        Complex.exp ((z * -radius x : ℝ) * Complex.I) =
        2 * Complex.I * (Real.sin (z * radius x) : ℂ) := by
      rw [Complex.exp_mul_I, show ((z * -radius x : ℝ) : ℂ) * Complex.I =
        ((-(z * radius x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have h1 : Complex.exp ((z * radius x : ℝ) * Complex.I) / ((z : ℂ) * Complex.I) -
        Complex.exp ((z * -radius x : ℝ) * Complex.I) / ((z : ℂ) * Complex.I) =
        (2 * Complex.I * (Real.sin (z * radius x) : ℂ)) / ((z : ℂ) * Complex.I) := by
      rw [← sub_div, hsin]
    rw [h1]
    push_cast
    field_simp [hzc, hrne, Complex.I_ne_zero]

end OMA.P_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := OMA.P_arxiv_2611_25844.solution
