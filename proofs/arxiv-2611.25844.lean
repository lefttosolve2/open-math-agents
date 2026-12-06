import OMAStatements.S_arxiv_2611_25844
import Mathlib

open OMA.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1mx : 0 < 1 - x ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
  have hrad_pos : 0 < radius x := by
    unfold radius
    exact div_pos one_pos hsqrt_pos
  have hrad_ne : (radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrad_pos.ne'
  have harg : z / Real.sqrt (1 - x ^ 2) = z * radius x := by
    unfold radius
    ring
  rw [harg]
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, Real.sinc_zero, Complex.ofReal_one]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have h2 : ((radius x - -radius x : ℝ) : ℂ) = 2 * (radius x : ℂ) := by
      push_cast
      ring
    rw [h2]
    exact div_self (mul_ne_zero two_ne_zero hrad_ne)
  · have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hci : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero hzc Complex.I_ne_zero
    let F : ℝ → ℂ := fun ξ => Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) / ((z : ℂ) * Complex.I)
    have hderiv : ∀ ξ ∈ Set.uIcc (-radius x) (radius x),
        HasDerivAt F (Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) ξ := by
      intro ξ _
      have hlin : HasDerivAt (fun t : ℝ => (((z * t : ℝ) : ℂ) * Complex.I)) ((z : ℂ) * Complex.I) ξ := by
        have h1 : HasDerivAt (fun t : ℝ => z * t) z ξ := by
          simpa using (hasDerivAt_id ξ).const_mul z
        have h2 := h1.ofReal_comp.mul_const Complex.I
        simpa using h2
      have hexp := hlin.cexp.div_const ((z : ℂ) * Complex.I)
      simpa [F, mul_div_cancel_right₀ _ hci] using hexp
    have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I))
        MeasureTheory.volume (-radius x) (radius x) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hsin : Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((z * (-radius x) : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * Complex.sin ((z * radius x : ℝ) : ℂ) := by
      rw [Complex.sin]
      have hneg : (((z * (-radius x) : ℝ) : ℂ) * Complex.I) = -((z * radius x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hneg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((z * radius x : ℝ) : ℂ) * Complex.I)
          = -(Complex.exp (-((z * radius x : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I)) := by ring
        _ = (Complex.exp (-((z * radius x : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I)) * (Complex.I ^ 2) := by
            rw [hI2]
            ring
        _ = 2 * Complex.I *
              ((Complex.exp (-((z * radius x : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by
            ring
    have hsinc : Real.sinc (z * radius x) = Real.sin (z * radius x) / (z * radius x) :=
      Real.sinc_of_ne_zero (mul_ne_zero hz hrad_pos.ne')
    rw [hsinc]
    have hLHS :
        (Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I) / ((z : ℂ) * Complex.I) -
          Complex.exp (((z * (-radius x) : ℝ) : ℂ) * Complex.I) / ((z : ℂ) * Complex.I)) /
            (2 * (radius x : ℂ)) =
          (Complex.exp (((z * radius x : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((z * (-radius x) : ℝ) : ℂ) * Complex.I)) /
              (((z : ℂ) * Complex.I) * (2 * (radius x : ℂ))) := by
      field_simp
    rw [hLHS, hsin, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul]
    push_cast
    field_simp [hzc, Complex.I_ne_zero, hrad_ne]
