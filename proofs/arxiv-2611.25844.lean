import OMAStatements.S_arxiv_2611_25844

open OMA.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hsqrt : 0 < Real.sqrt (1 - x ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).2 (abs_lt.mpr hx)))
  have hr : radius x ≠ 0 := (one_div_pos.mpr hsqrt).ne'
  have harg : z / Real.sqrt (1 - x ^ 2) = z * radius x := by
    rw [radius, one_div, div_eq_mul_inv]
  rw [harg]
  have hlen : (2 * (radius x : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hr)
  apply (div_eq_iff hlen).2
  by_cases hz : z = 0
  · subst z
    simp [intervalIntegral.integral_const, Complex.real_smul, two_mul]
  · have hscale := intervalIntegral.integral_comp_mul_left
      (a := -radius x) (b := radius x) (fun t : ℝ => Complex.exp (t * Complex.I)) hz
    rw [hscale, mul_neg, integral_exp_mul_I_eq_sinc]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    field_simp
