import OMAStatements.S_arxiv_2611_25844

open OMA.S_arxiv_2611_25844 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hr : 0 < radius x := by unfold radius; positivity
  set r := radius x with hrdef
  have harg : z / Real.sqrt (1 - x ^ 2) = z * r := by
    rw [hrdef, radius, mul_one_div]
  have hfun : (fun ξ : ℝ => Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) =
      fun ξ : ℝ => Complex.exp (((z : ℂ) * Complex.I) * ξ) := by
    funext ξ; push_cast; ring_nf
  rw [hfun, harg]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  by_cases hz : z = 0
  · subst hz
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Real.sinc_zero, Complex.ofReal_one]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz
    have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero hzc Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hz hr.ne')]
    push_cast
    set w : ℂ := (z : ℂ) * r with hw
    have e1 : (z : ℂ) * Complex.I * (r : ℂ) = w * Complex.I := by rw [hw]; ring
    have e2 : (z : ℂ) * Complex.I * (-(r : ℂ)) = -w * Complex.I := by rw [hw]; ring
    rw [e1, e2]
    have hs : Complex.sin w = (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) *
        Complex.I / 2 := by
      rw [← Complex.two_sin]; ring
    rw [hs]
    have hwne : w ≠ 0 := mul_ne_zero hzc hrc
    rw [hw]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf
